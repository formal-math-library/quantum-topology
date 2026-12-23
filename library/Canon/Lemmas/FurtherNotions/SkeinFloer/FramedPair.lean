/-
The framed Lagrangians of a Heegaard splitting are complex Lagrangians with spin structures.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.Handlebody
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.SymplecticForm
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedPair
import Canon.Lemmas.FurtherNotions.SkeinFloer.LastPair

/-!
# The framed Lagrangians are complex Lagrangians

The classes of the twisted representations that extend over a handlebody of a Heegaard splitting
form a complex Lagrangian with a spin structure in the twisted character variety.

## Main results

* `FurtherNotions.exists_isOpenEmbedding`: every explicit pair is an open part of the variety.
* `FurtherNotions.exists_chart`: the tuples of matrices near the representations of the closed surface.
* `FurtherNotions.exists_isEmbedding`: the intersection of the framed Lagrangians.
* `FurtherNotions.exists_spinLagrangian`: they are complex Lagrangians with spin structures.
-/

open FarTopology.SkeinFloer hiding Coord
open Manifold Set Topology FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions

universe u v

/-- The form is the only one which is the cup product of cocycles on every holomorphic family. -/
theorem form_eq_of_isTwistedCharacterVariety {n : ℕ}
    {σ : (x : TwistedCharacterVariety (n + 1)) →
      TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    (hσ : IsTwistedCharacterVariety σ TwistedCharacterVariety.mk) :
    TwistedCharacterVariety.form n = σ := by
  funext x
  obtain ⟨h1, h2⟩ := (TwistedCharacterVariety.exists_representatives x).choose_spec
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
  exact (apply_eq_twistedSurfaceForm hσ h1 h2 (v 0) (v 1)).symm

/-- The form of the twisted character variety is symplectic. -/
theorem isHolomorphicSymplecticForm_form (n : ℕ) :
    IsHolomorphicSymplecticForm (TwistedCharacterVariety.form n) := by
  obtain ⟨σ, h1, h2⟩ := TwistedCharacterVariety.exists_form n
  exact form_eq_of_isTwistedCharacterVariety h2 ▸ h1

/-- The form is the cup product of cocycles. -/
theorem isTwistedCharacterVariety_form (n : ℕ) :
    IsTwistedCharacterVariety (TwistedCharacterVariety.form n) TwistedCharacterVariety.mk := by
  obtain ⟨σ, -, h2⟩ := TwistedCharacterVariety.exists_form n
  exact form_eq_of_isTwistedCharacterVariety h2 ▸ h2

section ClassOf

variable {π : Type u} [Group π] {n : ℕ} (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)

/-- The class of a twisted representation of a group with standard generators. -/
def classOf (ρ : TwistedRep e) : TwistedCharacterVariety n :=
  TwistedCharacterVariety.mk ⟨ρ.1.comp e.toMonoidHom, ρ.2⟩

/-- Every twisted representation of the free group is one of a group with standard generators. -/
theorem exists_classOf_eq (ρ : TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n)))) :
    ∃ ρ' : TwistedRep e, ρ'.1.comp e.toMonoidHom = ρ.1 ∧
      classOf e ρ' = TwistedCharacterVariety.mk ρ := by
  have h : (ρ.1.comp e.symm.toMonoidHom).comp e.toMonoidHom = ρ.1 := by
    ext; simp
  refine ⟨⟨ρ.1.comp e.symm.toMonoidHom, ?_⟩, h, congrArg TwistedCharacterVariety.mk (Subtype.ext h)⟩
  exact (DFunLike.congr_fun h _).trans ρ.2

/-- The twisted character variety is that of every group with standard generators. -/
theorem isTwistedCharacterVariety_classOf
    (e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π) :
    IsTwistedCharacterVariety (TwistedCharacterVariety.form n) (classOf e) := by
  have H := isTwistedCharacterVariety_form n
  refine ⟨fun x => ?_, fun ρ ρ' => (H.2.1 _ _).trans (exists_congr fun A => ?_),
    fun m ρ t hρ => H.2.2 m (fun t => ⟨(ρ t).1.comp e.toMonoidHom, (ρ t).2⟩) t hρ⟩
  · obtain ⟨ρ, rfl⟩ := H.1 x
    exact (exists_classOf_eq e ρ).imp fun _ h => h.2
  · exact (e.surjective.forall (p := fun γ => ρ'.1 γ = A * ρ.1 γ * A⁻¹)).symm

end ClassOf

variable {Y : Type u} [TopologicalSpace Y] {g : ℕ}

/-- The class of a representation lies in the framed Lagrangian of a handlebody if and only if its
values at the first generators come from a representation of the group of the handlebody. -/
theorem classOf_mem_framedLagrangian_iff {π : Type v} [Group π]
    (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* π) {S U : Set Y} (hU : S ⊆ U) (z : S)
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup S z) (ρ : TwistedRep e) :
    classOf e ρ ∈ framedLagrangian hU z φ ↔
      ∃ η : FundamentalGroup U ⟨z, hU z.2⟩ →* SL(2, ℂ), ∀ s : Fin g ⊕ Fin g,
        ρ.1 (e (.of (s.map Fin.castSucc Fin.castSucc))) = η (inclusionMap hU z (φ (.of s))) := by
  refine ⟨fun ⟨ρ₀, ⟨η, hη⟩, h⟩ => ?_, fun ⟨η, hη⟩ => ⟨_, ⟨η, hη⟩, rfl⟩⟩
  obtain ⟨A, hA⟩ := ((isTwistedCharacterVariety_form g).2.1 _ _).1 h
  exact ⟨(MulAut.conj A).toMonoidHom.comp η, fun s => (hA _).trans (by rw [hη]; rfl)⟩

variable {U₀ U₁ : Set Y}

/-- **The explicit chart of the twisted character variety.**  When a symplectic manifold with two
Lagrangians is embedded onto the tuples near the representations of the closed surface, with the
Lagrangians onto the tuples which come from the handlebodies, then it is an open part of the twisted
character variety which contains the framed Lagrangians. -/
theorem exists_isOpenEmbedding {z : ↥(U₀ ∩ U₁)}
    {φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z} {A : LagrangianPair (g * 3)} {m : A.ambient → SurfaceTuple g}
    (hm : IsSmoothEmbedding 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) ω m)
    (hm' : range m = twistedNeighbourhood g)
    (hf : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
      A.form x ![v, w] = twistedSurfaceForm stabilise (m x)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x v)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x w))
    (h₀ : A.fst.carrier =
      m ⁻¹' factoringTuples ((inclusionMap inter_subset_left z).comp φ.toMonoidHom))
    (h₁ : A.snd.carrier =
      m ⁻¹' factoringTuples ((inclusionMap inter_subset_right z).comp φ.toMonoidHom)) :
    ∃ ι : A.ambient → TwistedCharacterVariety (g + 1),
      (∀ x ρ, ρ.matrices = stabilise (m x) → ι x = TwistedCharacterVariety.mk ρ) ∧
      IsOpenEmbedding ι ∧
      IsLocalDiffeomorph 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
        𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ω ι ∧
      (∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
        TwistedCharacterVariety.form g (ι x) ![mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
            𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ι x v,
          mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
            𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ι x w] = A.form x ![v, w]) ∧
      ι '' A.fst.carrier = framedLagrangian inter_subset_left z φ ∧
      ι '' A.snd.carrier = framedLagrangian inter_subset_right z φ := by
  let e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃*
    ULift.{u} (FreeGroup (Fin (g + 1) ⊕ Fin (g + 1))) := MulEquiv.ulift.symm
  have hc := isTwistedCharacterVariety_classOf e
  choose r hr using fun x => exists_matrices_eq e (stabilise_mem_twistedRepresentations
    (hm' ▸ mem_range_self x : m x ∈ twistedNeighbourhood g).1
    (hm' ▸ mem_range_self x : m x ∈ twistedNeighbourhood g).2)
  obtain ⟨h1, h2, h3⟩ := isOpenEmbedding_classOf hc hm hm' hr
  have key : ∀ {U : Set Y} (hU : U₀ ∩ U₁ ⊆ U), (classOf e ∘ r) '' (m ⁻¹' factoringTuples
      ((inclusionMap hU z).comp φ.toMonoidHom)) = framedLagrangian hU z φ := fun hU => by
    ext x
    obtain ⟨ρ, rfl⟩ := hc.1 x
    rw [mem_image_factoringTuples_iff hc.2.1 _ hm' hr ρ, classOf_mem_framedLagrangian_iff]
    rfl
  exact ⟨classOf e ∘ r, fun x ρ hρ => congrArg TwistedCharacterVariety.mk
      (matrices_injective ((hr x).trans hρ.symm)), h1, h2,
    fun x v w => (h3 x v w).trans (hf x v w).symm, (congrArg _ h₀).trans (key _),
    (congrArg _ h₁).trans (key _)⟩

/-- **The chart around the representations of the closed surface**: the tuples near them, completed
by a last pair, are an open part of the twisted character variety.  It contains the framed
Lagrangians, which consist of the tuples that come from representations of the groups of the
handlebodies. -/
theorem exists_chart [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    ∃ κ : twistedNeighbourhood g → TwistedCharacterVariety (g + 1), IsOpenEmbedding κ ∧
      (∀ x ρ, ρ.matrices = stabilise x.1 → κ x = TwistedCharacterVariety.mk ρ) ∧
      κ '' (Subtype.val ⁻¹' factoringTuples
        ((inclusionMap inter_subset_left z).comp φ.toMonoidHom)) =
          framedLagrangian inter_subset_left z φ ∧
      κ '' (Subtype.val ⁻¹' factoringTuples
        ((inclusionMap inter_subset_right z).comp φ.toMonoidHom)) =
          framedLagrangian inter_subset_right z φ := by
  obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ := exists_explicitPair h z φ
  obtain ⟨ι, hι, h1, -, -, hι₀, hι₁⟩ := exists_isOpenEmbedding hm hm' hf h₀ h₁
  let e : twistedNeighbourhood g ≃ₜ A.ambient :=
    (hm.isEmbedding.toHomeomorph.trans (.setCongr hm')).symm
  have he : ∀ x, m (e x) = x := fun x => congrArg Subtype.val (e.symm_apply_apply x)
  have key (T : Set (SurfaceTuple g)) : (ι ∘ e) '' (Subtype.val ⁻¹' T) = ι '' (m ⁻¹' T) := by
    rw [image_comp, e.image_eq_preimage_symm]
    rfl
  refine ⟨ι ∘ e, h1.comp e.isOpenEmbedding, fun x ρ hρ => hι _ _ (hρ.trans (by rw [he])), ?_, ?_⟩
  · rw [key, ← hι₀, h₀]
  · rw [key, ← hι₁, h₁]

/-- **The framed Lagrangians meet in the tuples which come from both handlebodies**: such a tuple
stands for the class of the representations with the anticommuting pair `!![i, 0; 0, -i]`,
`!![0, 1; -1, 0]` as their last pair. -/
theorem exists_isEmbedding [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    ∃ j : ↥(factoringTuples ((inclusionMap inter_subset_left z).comp φ.toMonoidHom) ∩
        factoringTuples ((inclusionMap inter_subset_right z).comp φ.toMonoidHom)) →
          TwistedCharacterVariety (g + 1), IsEmbedding j ∧
      range j = framedLagrangian inter_subset_left z φ ∩ framedLagrangian inter_subset_right z φ ∧
      ∀ x ρ, (∀ s, (ρ.1 (.of (s.map Fin.castSucc Fin.castSucc))).1 = matrixAt x.1 s) →
        (ρ.1 (.of (.inl (Fin.last g)))).1 = !![Complex.I, 0; 0, -Complex.I] →
        (ρ.1 (.of (.inr (Fin.last g)))).1 = !![0, 1; -1, 0] →
          j x = TwistedCharacterVariety.mk ρ := by
  obtain ⟨κ, hκ, hκ', h₀, h₁⟩ := exists_chart h z φ
  have hT : factoringTuples ((inclusionMap inter_subset_left z).comp φ.toMonoidHom) ∩
      factoringTuples ((inclusionMap inter_subset_right z).comp φ.toMonoidHom) ⊆
        twistedNeighbourhood g := fun x hx => hx.1.1
  refine ⟨κ ∘ inclusion hT, hκ.isEmbedding.comp (.inclusion hT), ?_, fun x ρ h1 h2 h3 => hκ' _ ρ
    ((matrices_eq_stabilise_iff (commutatorProduct_of_mem x.2.1) ρ).2 ⟨h1, h2, h3⟩)⟩
  rw [← h₀, ← h₁, ← image_inter hκ.injective, range_comp, range_inclusion]
  rfl

/-- The framed Lagrangians are simply connected, as products of copies of `SL₂(ℂ)`. -/
theorem simplyConnectedSpace_framedLagrangian [T2Space Y]
    (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    SimplyConnectedSpace ↥(framedLagrangian inter_subset_left z φ) ∧
      SimplyConnectedSpace ↥(framedLagrangian inter_subset_right z φ) := by
  obtain ⟨κ, hκ, -, h₀, h₁⟩ := exists_chart h z φ
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := FurtherTheory.SkeinFloer.exists_words h z φ
  have key : ∀ {T : Set (SurfaceTuple g)}, T ⊆ twistedNeighbourhood g → SimplyConnectedSpace T →
      SimplyConnectedSpace ↥(κ '' (Subtype.val ⁻¹' T)) := fun {T} hT _ => by
    have h1 : range (κ ∘ inclusion hT) = κ '' (Subtype.val ⁻¹' T) := by
      rw [range_comp, range_inclusion]
      rfl
    rw [← h1]
    exact (hκ.isEmbedding.comp
      (.inclusion hT)).toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  rw [← h₀, ← h₁]
  exact ⟨key (fun _ hx => hx.1)
      (FurtherTheory.SkeinFloer.simplyConnectedSpace_factoringTuples _ hw₀).1,
    key (fun _ hx => hx.1)
      (FurtherTheory.SkeinFloer.simplyConnectedSpace_factoringTuples _ hw₁).1⟩

/-- **The framed Lagrangians are complex Lagrangians** and have spin structures. -/
theorem exists_spinLagrangian [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    (∃ L : SpinLagrangian (isHolomorphicSymplecticForm_form g),
      L.carrier = framedLagrangian inter_subset_left z φ) ∧
    ∃ L : SpinLagrangian (isHolomorphicSymplecticForm_form g),
      L.carrier = framedLagrangian inter_subset_right z φ := by
  obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ := exists_explicitPair h z φ
  obtain ⟨ι, -, h1, h2, h3, h₀, h₁⟩ := exists_isOpenEmbedding hm hm' hf h₀ h₁
  rw [← h₀, ← h₁]
  exact ⟨exists_carrier_eq_image _ h1 h2 h3 A.fst, exists_carrier_eq_image _ h1 h2 h3 A.snd⟩

end FurtherNotions

end
