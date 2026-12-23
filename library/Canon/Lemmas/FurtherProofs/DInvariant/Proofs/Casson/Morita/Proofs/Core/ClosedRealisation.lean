import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Marking
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.MappingClassPresentation.FixedPoint
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.StandardGroup
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Marking

/-!
# The stabiliser of the surface word and the closed surface

A closed oriented surface of genus `g` has a free marking off a point in which the circle about
the point is the surface word.  An automorphism fixing the word descends to the closed surface,
where it is induced by a homeomorphism; this one preserves orientation since the automorphism is
symplectic on homology.  Conversely an orientation preserving homeomorphism fixing the point
induces, along a suitable path, an automorphism fixing the word.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_induces`: a homeomorphism in
  any marking.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_closedRealisation`: the
  surjection to the mapping class group, with the inner automorphisms modulo the word as kernel. -/

open Set Function Topology

open scoped Manifold ContDiff unitInterval commutatorElement

open FundamentalGroup (fundamentalGroupMulEquivOfPath)

open Canon (SurfaceWord.orientableWord)

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The generators as pairs of a handle and a side. -/
def sideEquiv (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun j := ![Sum.inl j.1, Sum.inr j.1] j.2
  invFun := Sum.elim (·, 0) (·, 1)
  left_inv := fun ⟨i, s⟩ => by fin_cases s <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- The surface word in the two namings of the generators. -/
theorem map_orientableWord (g : ℕ) :
    FreeGroup.map (sideEquiv g) (SurfaceWord.orientableWord g) = Surface.surfaceRelator g := by
  simp [SurfaceWord.orientableWord, Surface.surfaceRelator, map_list_prod, List.map_ofFn,
    Function.comp_def, sideEquiv, ← commutatorElement_def, map_commutatorElement]

/-- The preimage of a normal closure under an isomorphism. -/
theorem comap_normalClosure_singleton {G H : Type*} [Group G] [Group H] (σe : G ≃* H)
    (r : H) : (Subgroup.normalClosure {r}).comap σe.toMonoidHom =
      Subgroup.normalClosure {σe.symm r} := by
  have h : (Subgroup.normalClosure {σe.symm r}).map σe.toMonoidHom =
      Subgroup.normalClosure {r} := by
    rw [Subgroup.map_normalClosure _ _ σe.surjective, image_singleton]
    simp
  rw [← h, Subgroup.comap_map_eq_self_of_injective σe.injective]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A marking of a closed surface in which the circle about the missing point is the surface
word. -/
theorem exists_puncturedWordMarking (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) :
    ∃ (y : S) (e : EuclideanSpace ℝ (Fin 2) → S) (x' x'' : ↥({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup ↥({y}ᶜ : Set S) x')
      (w : Path x' x'') (ℓ : Path x'' x''),
      IsOpenEmbedding e ∧ e 0 = y ∧
      (∀ t, (ℓ t : S) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
      θ (Surface.surfaceRelator g) =
        FundamentalGroup.fromPath (.mk ((w.trans ℓ).trans w.symm)) ∧
      Surjective ((FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x').comp
        θ.toMonoidHom) ∧
      ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
          x').comp θ.toMonoidHom).ker =
        Subgroup.normalClosure {Surface.surfaceRelator g} := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hC : Canon.IsClosedTopologicalManifold 2 S := ⟨inferInstance, inferInstance, inferInstance,
    Canon.manifoldInterior_eq_univ_of_chartedSpace⟩
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hCo : Canon.IsOrientableManifold 2 S :=
    Canon.isOrientableManifold_of_manifoldOrientation Sg.orientation.toOther
  by_contra hG
  obtain ⟨D, P, -, -, -, hP, ⟨e₁⟩⟩ := id Sg.isOfType
  obtain rfl := Finset.card_eq_zero.1 hP
  let d : S ≃ₜ Surface.standard g :=
    e₁.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨f⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (d x)
  let q : PresentedGroup {Surface.surfaceRelator g} ≃* FundamentalGroup S x :=
    ((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective d x)).trans f).symm
  let a : Fin g → FundamentalGroup S x := fun i => q (PresentedGroup.of (.inl i))
  let b : Fin g → FundamentalGroup S x := fun i => q (PresentedGroup.of (.inr i))
  have hlift : (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2) =
      (q.toMonoidHom.comp (PresentedGroup.mk _)).comp (FreeGroup.map (sideEquiv g)) := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, s⟩ => ?_
    fin_cases s <;> simp [a, b, sideEquiv, PresentedGroup.of]
  have hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b := by
    refine ⟨?_, ?_⟩
    · rw [hlift]
      exact (q.surjective.comp (PresentedGroup.mk_surjective _)).comp
        (FreeGroup.freeGroupCongr (sideEquiv g)).surjective
    · rw [hlift, ← MonoidHom.comap_ker, ← MonoidHom.comap_ker,
        (MonoidHom.ker_eq_bot_iff _).2 q.injective, MonoidHom.comap_bot,
        show (PresentedGroup.mk {Surface.surfaceRelator g}).ker =
          Subgroup.normalClosure {Surface.surfaceRelator g} from QuotientGroup.ker_mk' _,
        show (FreeGroup.map (sideEquiv g)) =
          (FreeGroup.freeGroupCongr (sideEquiv g)).toMonoidHom from rfl,
        comap_normalClosure_singleton]
      congr 2
      rw [MulEquiv.symm_apply_eq]
      exact (map_orientableWord g).symm
  obtain ⟨y, e, x', x'', θ₀, c, w, ℓ, he, he0, hℓ, hR, hθ⟩ :=
    Canon.CassonHeegaard.exists_puncturedMarking hC hCo hg hab
  let σe := FreeGroup.freeGroupCongr (sideEquiv g)
  let θ := σe.symm.trans θ₀
  have hη : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
      x').comp θ.toMonoidHom =
      ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp
        (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2)).comp
        σe.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    obtain ⟨j, rfl⟩ := (sideEquiv g).surjective j
    simp only [θ, σe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      FreeGroup.freeGroupCongr_symm, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of,
      Equiv.symm_apply_apply, FreeGroup.lift_apply_of]
    exact hθ j
  refine hG ⟨y, e, x', x'', θ, w, ℓ, he, he0, hℓ, ?_, ?_, ?_⟩
  · rw [← hR, ← map_orientableWord]
    exact congrArg θ₀ (σe.symm_apply_apply _)
  · rw [hη]
    exact ((fundamentalGroupMulEquivOfPath c).surjective.comp hab.surjective).comp
      σe.symm.surjective
  · rw [hη, ← MonoidHom.comap_ker, ← MonoidHom.comap_ker,
      (MonoidHom.ker_eq_bot_iff _).2 (fundamentalGroupMulEquivOfPath c).injective,
      MonoidHom.comap_bot, hab.ker_eq, comap_normalClosure_singleton]
    congr 2
    exact map_orientableWord g

/-- Fixing the surface word keeps its normal closure. -/
private theorem map_normalClosure_eq (α : wordStabilizer g) :
    (Subgroup.normalClosure {Surface.surfaceRelator g}).map (α : Aut g).toMonoidHom =
      Subgroup.normalClosure {Surface.surfaceRelator g} := by
  rw [Subgroup.map_normalClosure _ _ (α : Aut g).surjective, image_singleton]
  exact congrArg (fun z => Subgroup.normalClosure {z}) α.2

/-- The pairing of an image chain is the pairing of the pulled back homomorphisms. -/
private theorem homPairing_chainsMap₂ {G : Type} [Group G] (f : G →* G)
    (A B : G →* Multiplicative ℤ) (u : G × G →₀ ℤ) :
    groupHomology.homPairing A B
        (groupHomology.chainsMap₂ f (groupHomology.trivialResHom f) u) =
      groupHomology.homPairing (A.comp f) (B.comp f) u := by
  rw [← groupHomology.homPairing_mapDomain]
  congr 1
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, hu, hv]
    exact Finsupp.mapDomain_add.symm
  | single q n => simp [groupHomology.trivialResHom, Finsupp.mapDomain_single]

/-- A homeomorphism inducing a symplectic automorphism of the marking preserves orientation. -/
private theorem mem_homeoGroup_of_induces (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g) {x : S}
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x} (hsurj : Surjective η)
    (hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g}) (α : wordStabilizer g)
    {f : S ≃ₜ S} (hf : f.Induces η (α : Aut g)) :
    f ∈ Surface.homeoGroup Sg.orientation (∅ : Set S) := by
  classical
  have := Sg.isOfType.pathConnectedSpace
  obtain ⟨p, hp⟩ := hf
  refine Surface.mem_homeoGroup_empty (by_contra fun hrev => ?_)
  let G := FundamentalGroup.Concat S x
  let ε : FreeGroup (Fin g ⊕ Fin g) →* G := (MulEquiv.inv' _).toMonoidHom.comp η
  have hεker : ε.ker = Subgroup.normalClosure {Surface.surfaceRelator g} := by
    rw [← hker]
    exact MonoidHom.ker_mulEquiv_comp η (MulEquiv.inv' (FundamentalGroup S x))
  have hεsurj : Surjective ε := (MulEquiv.inv' _).surjective.comp hsurj
  have hεα : ∀ z, f.mulAutFundamentalGroup p (ε z) = ε ((α : Aut g) z) := fun z => by
    refine MulOpposite.unop_injective ?_
    show fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (f : C(S, S)) x (η z)⁻¹) =
      (η ((α : Aut g) z))⁻¹
    rw [hp, map_inv, map_inv]
  -- the coordinates of a class, on the surface group
  have hcoord : ∀ s, ∃ A : G →* Multiplicative ℤ, ∀ z, (A (ε z)).toAdd = cl z s := fun s => by
    let A₀ : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun z : FreeGroup (Fin g ⊕ Fin g) => Multiplicative.ofAdd (cl z s))
        fun u v => by simp
    refine ⟨ε.liftOfSurjective hεsurj ⟨A₀, ?_⟩, fun z => ?_⟩
    · rw [hεker]
      refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
      simp [A₀, cl_surfaceRelator]
    · rw [MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
      rfl
  obtain ⟨A, hA⟩ := hcoord (.inl ⟨0, hg⟩)
  obtain ⟨B, hB⟩ := hcoord (.inr ⟨0, hg⟩)
  let L : List (G × G) := List.ofFn fun i => (ε (genA i), ε (genB i))
  have hL : (L.map fun u => u.1 * u.2 * u.1⁻¹ * u.2⁻¹).prod = 1 := by
    have h : ε (Surface.surfaceRelator g) = 1 := by
      rw [← MonoidHom.mem_ker, hεker]
      exact Subgroup.subset_normalClosure rfl
    rw [← h, Surface.surfaceRelator, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 1
    exact List.ofFn_inj.2 (funext fun i => by simp [genA, genB])
  let z : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ) :=
    ⟨_, groupHomology.commutatorChain_mem_cycles₂ hL⟩
  have hz : groupHomology.homPairing A B z.1 = 1 := by
    rw [groupHomology.homPairing_commutatorChain, List.map_ofFn, List.sum_ofFn,
      Finset.sum_eq_single (⟨0, hg⟩ : Fin g)]
    · simp [hA, hB]
    · intro i _ hi
      simp [hA, hB, Ne.symm hi]
    · simp
  have hz' : groupHomology.homPairing (A.comp (f.mulAutFundamentalGroup p).toMonoidHom)
      (B.comp (f.mulAutFundamentalGroup p).toMonoidHom) z.1 = 1 := by
    rw [groupHomology.homPairing_commutatorChain, List.map_ofFn, List.sum_ofFn]
    have h := congrFun (congrFun (SymplecticGroup.mem_iff.1 (classMatrix_mem_symplecticGroup α))
      (.inl ⟨0, hg⟩)) (.inr ⟨0, hg⟩)
    simp [Matrix.mul_apply, Matrix.J, Matrix.one_apply, Fintype.sum_sum_type] at h
    simp [hεα, hA, hB, classMatrix, mul_comm] at h ⊢
    linarith
  have hmap := Sg.map_secondHomology_eq_neg_id f p hrev
  have hclass : groupHomology.H2π _ (groupHomology.mapCycles₂
      (f.mulAutFundamentalGroup p).toMonoidHom (groupHomology.trivialResHom _) z) =
      groupHomology.H2π _ (-z) := by
    rw [map_neg, ← CategoryTheory.ConcreteCategory.comp_apply, ← groupHomology.H2π_comp_map,
      CategoryTheory.ConcreteCategory.comp_apply, hmap]
    rfl
  have := groupHomology.homPairing_eq_of_H2π_eq A B hclass
  rw [groupHomology.coe_mapCycles₂] at this
  rw [homPairing_chainsMap₂, hz', Submodule.coe_neg, map_neg, hz] at this
  omega

/-- An automorphism fixing the surface word is induced by an orientation preserving
homeomorphism in every marking of a closed surface. -/
theorem exists_induces (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g) {x : S}
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x} (hsurj : Surjective η)
    (hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g}) (α : wordStabilizer g) :
    ∃ f : Surface.homeoGroup Sg.orientation (∅ : Set S),
      (f : S ≃ₜ S).Induces η (α : Aut g) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.pathConnectedSpace
  let π := FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {Surface.surfaceRelator g}
  let θb : π →* FundamentalGroup S x := QuotientGroup.lift _ η hker.ge
  have hθb : Bijective θb := by
    refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun a => ?_⟩
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
      exact (QuotientGroup.eq_one_iff z).2 (hker ▸ MonoidHom.mem_ker.2 hz)
    · obtain ⟨z, rfl⟩ := hsurj a
      exact ⟨QuotientGroup.mk z, rfl⟩
  let E := MulEquiv.ofBijective θb hθb
  let ψ : MulAut π := QuotientGroup.congr _ _ (α : Aut g) (map_normalClosure_eq α)
  obtain ⟨f, hfx, b, hb⟩ := Sg.isOfType.exists_homeomorph_map_eq_conj (g := g) hg
    (MulAut.congr E ψ)
  have hrefl : ∀ (z : S) (r : f x = z) (a : FundamentalGroup S x),
      FundamentalGroup.mapOfEq (f : C(S, S)) r a = fundamentalGroupMulEquivOfPath
        ((Path.refl z).cast r rfl) (FundamentalGroup.map (f : C(S, S)) x a) := by
    rintro z rfl a
    refine (FundamentalGroup.mapOfEq_rfl_apply _ _).trans ?_
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl
      (FundamentalGroup.map (f : C(S, S)) x a)).symm
  obtain ⟨c, hc⟩ := hθb.2 b
  have h₁ : f.Induces θb (MulAut.conj c * ψ) := ⟨(Path.refl _).cast hfx rfl, fun z => by
    have hE : MulAut.congr E ψ (θb z) = θb (ψ z) := by
      show E (ψ (E.symm (E z))) = _
      rw [E.symm_apply_apply]
      rfl
    rw [← hrefl _ hfx, hb, hE, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, hc]⟩
  obtain ⟨p, hp⟩ : f.Induces θb ψ := by
    have h₂ := h₁.conj_mul c⁻¹
    rwa [← mul_assoc, ← map_mul MulAut.conj, inv_mul_cancel, map_one MulAut.conj, one_mul] at h₂
  have h : f.Induces η (α : Aut g) := ⟨p, fun z => hp (QuotientGroup.mk z)⟩
  exact ⟨⟨f, mem_homeoGroup_of_induces Sg hg hsurj hker α h⟩, h⟩

/-- **The stabiliser of the surface word maps onto the mapping class group of the closed
surface.** -/
theorem exists_closedRealisation (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) :
    ∃ (x : S) (η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x)
      (Ψ : wordStabilizer g →* Surface.HomeoMod Sg.orientation (∅ : Set S)),
      Surjective η ∧ η.ker = Subgroup.normalClosure {Surface.surfaceRelator g} ∧ Surjective Ψ ∧
      (∀ α : wordStabilizer g, ∃ f : Surface.homeoGroup Sg.orientation (∅ : Set S),
        Ψ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g)) ∧
      ∀ α, Ψ α = 1 → ∃ w, ∀ z, (w * z * w⁻¹)⁻¹ * (α : Aut g)⁻¹ z ∈
        Subgroup.normalClosure {Surface.surfaceRelator g} := by
  classical
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.pathConnectedSpace
  by_contra hG
  obtain ⟨y, e, x', x'', θ, w, ℓ, he, he0, hℓ, hR, hsurj, hker⟩ :=
    exists_puncturedWordMarking Sg hg
  set ι : C(↥({y}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  set η := (FundamentalGroup.map ι x').comp θ.toMonoidHom
  let π := FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {Surface.surfaceRelator g}
  let θb : π →* FundamentalGroup S (x' : S) := QuotientGroup.lift _ η hker.ge
  have hθb : Bijective θb := by
    refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun a => ?_⟩
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
      exact (QuotientGroup.eq_one_iff z).2 (hker ▸ MonoidHom.mem_ker.2 hz)
    · obtain ⟨z, rfl⟩ := hsurj a
      exact ⟨QuotientGroup.mk z, rfl⟩
  let desc : wordStabilizer g →* MulAut π :=
    MonoidHom.mk' (fun α => QuotientGroup.congr _ _ (α : Aut g) (map_normalClosure_eq α))
      fun α β => MulEquiv.ext fun z => by
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
        rfl
  have hdesc : ∀ (α : wordStabilizer g) (f : S ≃ₜ S),
      f.Induces θb (desc α) ↔ f.Induces η (α : Aut g) := fun α f => by
    refine ⟨fun ⟨p, hp⟩ => ⟨p, fun z => hp (QuotientGroup.mk z)⟩, fun ⟨p, hp⟩ => ⟨p, fun z => ?_⟩⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    exact hp z
  obtain ⟨Γ, Ψ₀, hΨ, hΨsurj, hΨker⟩ := Sg.exists_markingHom (by omega) θb hθb
  choose F hF using exists_induces Sg (by omega) hsurj hker
  have hmem : ∀ α, desc α ∈ Γ := fun α => (hΨ (F α) _ ((hdesc α _).2 (hF α))).1
  let Ψ : wordStabilizer g →* Surface.HomeoMod Sg.orientation (∅ : Set S) :=
    Ψ₀.comp (desc.codRestrict Γ hmem)
  have hΨF : ∀ α, Ψ α = QuotientGroup.mk (F α) := fun α =>
    (hΨ (F α) _ ((hdesc α _).2 (hF α))).2
  refine hG ⟨x', η, Ψ, hsurj, hker, fun ξ => ?_, fun α => ⟨F α, hΨF α, hF α⟩, fun α hα => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ξ
    obtain ⟨f₁, hf₁, hiso⟩ := Surface.exists_fixing_isotopicThrough
      (G := Surface.homeoGroup Sg.orientation (∅ : Set S)) (x := y)
      (Surface.diffeoGroup_le_homeoGroup ∅)
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) BoundarylessManifold.isInteriorPoint f.2
    obtain ⟨hf₁G, hf₁y⟩ := Homeomorph.mem_inf_fixing_singleton.1 hf₁
    obtain ⟨α, p, hαR, hp⟩ := Canon.CassonHeegaard.exists_relatorAutomorphism he he0 θ w ℓ hℓ hR
      f₁ hf₁y (hf₁G.1.otherPreservingAt_of_fixed he (p := 0) (by rw [he0, hf₁y]))
    have hind : (f₁ : S ≃ₜ S).Induces η α := ⟨p, hp⟩
    let a : wordStabilizer g := ⟨α, hαR⟩
    refine ⟨a, ?_⟩
    obtain ⟨_, h⟩ := hΨ ⟨f₁, hf₁G⟩ _ ((hdesc a _).2 hind)
    exact h.trans (Surface.HomeoMod.mk_eq_mk_iff.2 hiso).symm
  · obtain ⟨c, hc⟩ := (hΨker _).1 hα
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨c⁻¹, fun z => QuotientGroup.eq.1 ((desc α).injective ?_)⟩
    have h := fun u => DFunLike.congr_fun hc u
    show (desc α) _ = QuotientGroup.mk ((α : Aut g) ((α : Aut g)⁻¹ z))
    rw [MulAut.apply_inv_self]
    show ((desc.codRestrict Γ hmem α : Γ) : MulAut π) _ = _
    rw [← h]
    simp [mul_assoc]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
