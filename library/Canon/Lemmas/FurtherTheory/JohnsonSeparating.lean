/-
Twists about separating curves of every genus split move loops into the second commutator term.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.Amalgam
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitModel
import Canon.Lemmas.StableMappingClass.SeparatingCurve.TwistConjugation
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.SymplecticForm
import Canon.Surface.DehnTwist
import Mathlib.GroupTheory.Nilpotent

/-!
# The action of a separating twist on the loops

On a surface of type `(h + k, 1, 0)` take a curve which cuts off a piece of type `(h, 1, 0)`. In a
basis of the loops cut along the curve the twist about it conjugates the generators of that piece by
the curve, a product of commutators, and fixes the others; so it moves every loop by an element of
the second term of the lower central series.

## Main results

* `FurtherTheory.JohnsonSeparating.exists_separatingTwist_displacement_mem`: such a curve and twist.
-/

open Set Function Topology
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherTheory.JohnsonSeparating

open Surface FundamentalGroup StableMappingClass

/-- An endomorphism which on generators conjugates by elements of the commutator subgroup moves
every element by an element of the next term. -/
theorem displacement_mem {G ι : Type*} [Group G] (e : G ≃* FreeGroup ι) (F : G →* G)
    (hF : ∀ i, ∃ c ∈ _root_.commutator G,
      F (e.symm (FreeGroup.of i)) = c * e.symm (FreeGroup.of i) * c⁻¹) (x : G) :
    F x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let p := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)
  have hp : (p.comp F).comp e.symm.toMonoidHom = p.comp e.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by
      obtain ⟨c, hc, hi⟩ := hF i
      have hz : Commute (p c) (p (e.symm (FreeGroup.of i))) :=
        commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement p _ _).symm.trans
          ((QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator
            (by rwa [Subgroup.top_lowerCentralSeries_one]) (Subgroup.mem_top _)))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi]
      rw [map_mul, map_mul, map_inv, hz.eq, mul_inv_cancel_right]
  refine (QuotientGroup.eq_one_iff _).1 (show p (F x * x⁻¹) = 1 from ?_)
  rw [map_mul, map_inv, mul_inv_eq_one]
  obtain ⟨z, rfl⟩ := e.symm.surjective x
  exact DFunLike.congr_fun hp z

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}

/-- **A separating twist for every split of the genus**: a curve with sides of types `(h, 1, 0)`
and `(k, 2, 0)` and a representative of the twist about it whose action on the loops at a boundary
point moves every loop by an element of the second term of the lower central series. -/
theorem exists_separatingTwist_displacement_mem {h k : ℕ} (hS : IsOfType S (h + k) 1 0)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (C : Set S) (f : diffeoGroup o (∅ : Set S)),
      (∃ A B : Set S, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = C ∧
        IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0) ∧
      IsDehnTwist o ∅ C (QuotientGroup.mk f) ∧
      ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) w * w⁻¹ ∈
        (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2 := by
  have := hS.locallyPathConnectedSpace
  obtain ⟨c, hc1, -, hci, hrange, -⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨e, A, B, hemb, hsm, hor, hA, hB, hcov, hcap, hside, hAt, hBt, hpA, hpB, hrim, hopen⟩ :=
    exists_annulus_sides o hS
  have hbij := fun p => AnnulusExtension.bijective_mfderiv_of_preserves hor p
  obtain ⟨f₀, hfe, hfo⟩ :=
    AnnulusExtension.exists_twist o hemb.injective hsm hbij (disjoint_empty (range e))
  simp only [sub_nonpos, sub_nonneg] at hside
  let mid : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let γ : C(Circle, S) :=
    ⟨fun z => e (z, mid), hsm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hmid : ∀ z : Circle, γ z ∈ A ∧ γ z ∈ B := fun z =>
    ⟨(hside _).1.2 le_rfl, (hside _).2.2 le_rfl⟩
  have hcore : ∀ z : Circle, γ z ∈ e '' {p | (p.2 : ℝ) = 1 / 2} := fun z => ⟨_, rfl, rfl⟩
  have hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hrange ▸ mem_range_self z
  have hcB : ∀ z, c z ∈ B := fun z =>
    ((eq_univ_iff_forall.1 hcov) _).resolve_left (hrim _ (hcb z))
  let γA : C(Circle, ↥A) := ⟨fun z => ⟨γ z, (hmid z).1⟩, by fun_prop⟩
  let γB : C(Circle, ↥B) := ⟨fun z => ⟨γ z, (hmid z).2⟩, by fun_prop⟩
  let δ : C(Circle, ↥B) := ⟨fun z => ⟨c z, hcB z⟩, by fun_prop⟩
  -- the open band around the curve
  let band : Circle × ℝ → S := fun p => e (p.1, unitInterval.sigmoid p.2)
  have hband : IsEmbedding band :=
    hemb.comp (IsEmbedding.id.prodMap Topology.isEmbedding_sigmoid)
  have hbandr : range band = e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨s, hs⟩ : (p.2 : ℝ) ∈ range Real.sigmoid := by rwa [Real.range_sigmoid]
      exact ⟨(p.1, s), congrArg e (Prod.ext rfl (Subtype.ext hs))⟩
  let ψ : (Circle × ℝ) ≃ₜ ↥(e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
    hband.toHomeomorph.trans (Homeomorph.setCongr hbandr)
  have h0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero, one_div]
  have hsgn : ∀ (z : Circle) (s : ℝ), (band (z, s) ∈ A ↔ s ≤ 0) ∧ (band (z, s) ∈ B ↔ 0 ≤ s) := by
    intro z s
    refine ⟨(hside _).1.trans ?_, (hside _).2.trans ?_⟩
    · show Real.sigmoid s ≤ 1 / 2 ↔ _
      rw [← h0, Real.sigmoid_le_iff]
    · show 1 / 2 ≤ Real.sigmoid s ↔ _
      rw [← h0, Real.sigmoid_le_iff]
  obtain ⟨e', ε, y, hy, -, hcl, hfst, hlst⟩ := exists_mulEquiv_split hopen ψ.symm hA hB hcov
    (hcap.subset.trans (image_mono fun p (hp : (p.2 : ℝ) = 1 / 2) => by
      show 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1
      rw [hp]; norm_num))
    (fun u => by
      obtain ⟨p, rfl⟩ := ψ.surjective u
      rw [ψ.symm_apply_apply]
      exact (hsgn p.1 p.2).1)
    (fun u => by
      obtain ⟨p, rfl⟩ := ψ.surjective u
      rw [ψ.symm_apply_apply]
      exact (hsgn p.1 p.2).2)
    (γA := γA) (γB := γB) (fun z => by
      show γ z = e (z, unitInterval.sigmoid 0)
      exact congrArg (fun u => e (z, u)) (Subtype.ext h0.symm))
    (b := γ 1) rfl rfl (fun z => rfl) hAt hBt (fun z => hpA _ (hcore z))
    (fun z => hpB _ (Or.inl (hcore z))) δ (fun z z' hz => hci (congrArg Subtype.val hz))
    (fun z => hpB _ (Or.inr (hcb z)))
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => hrim _ (hcb z') (by
      rw [show c z' = γ z from congrArg Subtype.val (hz'.trans hz.symm)]
      exact (hmid z).1))
  -- the representative which fixes the outer side
  obtain ⟨f, hf, hfix, hconj, -⟩ := exists_twist_rep_lower (o := o) hemb.injective hsm hbij
    (disjoint_empty _) hfe hfo (A := A) (B := B) (fun p hp => (hside p).1.2 hp)
    (fun p hp => (hside p).2.1 hp) (by
      rw [show (Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥A) =
        Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ by
          ext x
          refine not_congr ⟨?_, ?_⟩
          · rintro ⟨p, ⟨h1, h2⟩, hp⟩
            exact ⟨p, ⟨h1, by linarith⟩, hp⟩
          · rintro ⟨p, ⟨h1, -⟩, hp⟩
            exact ⟨p, ⟨h1, (hside p).1.1 (hp ▸ x.2)⟩, hp⟩]
      exact hopen.isClosed_compl.preimage continuous_subtype_val) γ (fun z => rfl)
  have hγ1 : (f : S ≃ₜ S) (γ 1) = γ 1 := hfix _ (hmid 1).2
  have hζ : circleClass γ ∈ _root_.commutator (FundamentalGroup S (γ 1)) := by
    have hR : firstHandles h k (surfaceRelator h) ∈ _root_.commutator _ := by
      rw [surfaceRelator, map_list_prod]
      refine list_prod_mem fun z hz => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      simp only [map_mul, map_inv]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hz := Subgroup.mem_map_of_mem e'.symm.toMonoidHom
      (Subgroup.zpow_mem _ hR (ε : ℤ))
    rw [← hcl, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e'.symm.surjective, ← _root_.commutator_def,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hz
    refine Eq.mp (congrArg (· ∈ _) ?_) hz
    rw [mapOfEq_apply]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => rfl)))
  have hgen : ∀ x, mapOfEq ((f : S ≃ₜ S) : C(S, S)) hγ1 x * x⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S (γ 1))).lowerCentralSeries 2 := by
    refine displacement_mem e' _ fun i => ?_
    have hA' : ∀ a, ∃ c ∈ _root_.commutator (FundamentalGroup S (γ 1)),
        mapOfEq ((f : S ≃ₜ S) : C(S, S)) hγ1 (e'.symm (firstHandles h k a)) =
          c * e'.symm (firstHandles h k a) * c⁻¹ := fun a => by
      obtain ⟨p, hp⟩ := hfst a
      exact ⟨_, hζ, by rw [← hp, e'.symm_apply_apply, hconj (γA 1) rfl hγ1 p]⟩
    have hB' : ∀ a, ∃ c ∈ _root_.commutator (FundamentalGroup S (γ 1)),
        mapOfEq ((f : S ≃ₜ S) : C(S, S)) hγ1 (e'.symm (lastHandles h k a)) =
          c * e'.symm (lastHandles h k a) * c⁻¹ := fun a => by
      obtain ⟨q, hq⟩ := hlst a
      exact ⟨1, one_mem _, by
        rw [← hq, e'.symm_apply_apply, mapOfEq_subtype_eq_self rfl _ hγ1 hfix q, one_mul,
          inv_one, mul_one]⟩
    rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [firstHandles] using hA' (FreeGroup.of (Sum.inl j))
    · simpa [lastHandles] using hB' (FreeGroup.of (Sum.inl j))
    · simpa [firstHandles] using hA' (FreeGroup.of (Sum.inr j))
    · simpa [lastHandles] using hB' (FreeGroup.of (Sum.inr j))
  -- move the base point along the outer side
  obtain ⟨q, -⟩ := hy
  let Q : Path (γ 1) x₀ := (q.map continuous_subtype_val).cast rfl hc1.symm
  refine ⟨_, f, ⟨A, B, hA, hB, hcov, hcap, hAt, hBt⟩,
    ⟨e, f₀, hemb, hsm, hor, disjoint_empty _, rfl, hfe, hfo, hf.symm⟩, fun w => ?_⟩
  obtain ⟨z, rfl⟩ := (fundamentalGroupMulEquivOfPath Q).surjective w
  rw [mapOfEq_mulEquivOfPath_self ((f : S ≃ₜ S) : C(S, S)) hγ1 (f.2.1.2 x₀ hx₀) Q
    (fun t => hfix _ (q t).2) z, ← map_inv, ← map_mul]
  exact Subgroup.lowerCentralSeries_mono 2 le_top ((Subgroup.map_lowerCentralSeries _
    (fundamentalGroupMulEquivOfPath Q).toMonoidHom 2).le (Subgroup.mem_map_of_mem _ (hgen z)))

end FurtherTheory.JohnsonSeparating
