/-
The cohomology of two spheres meeting in a point.
-/
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Two spheres meeting in a point

Let a space be the union of two closed sets, each homeomorphic to the one-point compactification
of the plane, that meet in one point.  In positive degrees its cohomology is the product of those
of the two sets, by restriction.

## Main results

* `FurtherTheory.TwoSpheres.bijective_restrict`.
-/

open Set Topology AlgebraicTopology OnePoint

namespace FurtherTheory.TwoSpheres

variable {X : Type} [TopologicalSpace X] {S T A B : Set X} {p : X}

/-- Homotopies of two closed sets meeting in a point, both fixing it, glue on their union. -/
theorem exists_glue (hA : IsClosed {y : ↥(A ∪ B) | (y : X) ∈ A})
    (hB : IsClosed {y : ↥(A ∪ B) | (y : X) ∈ B}) (hAB : A ∩ B ⊆ {p})
    (F : C(unitInterval × A, A)) (G : C(unitInterval × B, B))
    (hFp : ∀ (τ : unitInterval) (a : A), (a : X) = p → (F (τ, a) : X) = p)
    (hGp : ∀ (τ : unitInterval) (b : B), (b : X) = p → (G (τ, b) : X) = p) :
    ∃ H : C(unitInterval × ↥(A ∪ B), ↥(A ∪ B)),
      (∀ τ (y : ↥(A ∪ B)) (h : (y : X) ∈ A), (H (τ, y) : X) = F (τ, ⟨y, h⟩)) ∧
        ∀ τ (y : ↥(A ∪ B)) (h : (y : X) ∈ B), (H (τ, y) : X) = G (τ, ⟨y, h⟩) := by
  classical
  let g : unitInterval × ↥(A ∪ B) → ↥(A ∪ B) := fun z =>
    if h : (z.2 : X) ∈ A then ⟨F (z.1, ⟨z.2, h⟩), Or.inl (F _).2⟩
    else ⟨G (z.1, ⟨z.2, z.2.2.resolve_left h⟩), Or.inr (G _).2⟩
  have hgA : ∀ τ (y : ↥(A ∪ B)) (h : (y : X) ∈ A), (g (τ, y) : X) = F (τ, ⟨y, h⟩) := fun τ y h => by
    simp only [g, dif_pos h]
  have hgB : ∀ τ (y : ↥(A ∪ B)) (h : (y : X) ∈ B), (g (τ, y) : X) = G (τ, ⟨y, h⟩) := by
    intro τ y h
    by_cases h' : (y : X) ∈ A
    · rw [hgA τ y h', hFp τ _ (hAB ⟨h', h⟩), hGp τ _ (hAB ⟨h', h⟩)]
    · simp only [g, dif_neg h']
  have cA : IsClosed {z : unitInterval × ↥(A ∪ B) | (z.2 : X) ∈ A} := hA.preimage continuous_snd
  have cB : IsClosed {z : unitInterval × ↥(A ∪ B) | (z.2 : X) ∈ B} := hB.preimage continuous_snd
  have hc : ∀ {C : Set X} (K : C(unitInterval × C, C)),
      (∀ τ (y : ↥(A ∪ B)) (h : (y : X) ∈ C), (g (τ, y) : X) = K (τ, ⟨y, h⟩)) →
      ContinuousOn (fun z => (g z : X)) {z : unitInterval × ↥(A ∪ B) | (z.2 : X) ∈ C} := by
    intro C K hK
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp K.continuous).comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          fun z => z.2)))).congr fun z => ?_
    exact (hK z.1.1 z.1.2 z.2).symm
  have hg : Continuous g := by
    rw [continuous_induced_rng, ← continuousOn_univ, ← show
      {z : unitInterval × ↥(A ∪ B) | (z.2 : X) ∈ A} ∪ {z | (z.2 : X) ∈ B} = univ from
      eq_univ_of_forall fun z => z.2.2]
    exact (hc F hgA).union_of_isClosed (hc G hgB) cA cB
  exact ⟨⟨g, hg⟩, hgA, hgB⟩

/-- A plane with its origin at `p` contracts to `p`. -/
theorem exists_scaling {C : Set X} (e : C ≃ₜ OnePoint ℂ) (hp : p ∈ C)
    (h0 : e ⟨p, hp⟩ = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ H : C(unitInterval × ↥(C \ {((e.symm ∞ : C) : X)}), ↥(C \ {((e.symm ∞ : C) : X)})),
      (∀ t, H (0, t) = t) ∧ (∀ t, (H (1, t) : X) = p) ∧
      ∀ τ (t : ↥(C \ {((e.symm ∞ : C) : X)})), (t : X) = p → (H (τ, t) : X) = p := by
  set D := C \ {((e.symm ∞ : C) : X)} with hD
  have hne : ∀ t : D, e ⟨t, t.2.1⟩ ∈ Set.range ((↑) : ℂ → OnePoint ℂ) := fun t => by
    rcases h : e ⟨t, t.2.1⟩ with _ | u
    · exact absurd (congrArg (fun c : C => (c : X)) (e.eq_symm_apply.2 h)) t.2.2
    · exact ⟨u, rfl⟩
  let c : D → ℂ := fun t => OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm ⟨_, hne t⟩
  have hc : Continuous c :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm.continuous.comp
    ((e.continuous.comp (continuous_subtype_val.subtype_mk fun t : D => t.2.1)).subtype_mk hne)
  have hce : ∀ t : D, (c t : OnePoint ℂ) = e ⟨t, t.2.1⟩ := fun t =>
    congrArg Subtype.val
      (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hne t⟩)
  let z : unitInterval × D → ℂ := fun w => (1 - (w.1 : ℝ) : ℂ) * c w.2
  have hz : Continuous z := by fun_prop
  have hmem : ∀ w, ((e.symm (z w : OnePoint ℂ) : C) : X) ∈ D := fun w =>
    ⟨(e.symm _).2, fun h => OnePoint.coe_ne_infty (z w)
      (e.symm.injective (Subtype.ext h))⟩
  refine ⟨⟨fun w => ⟨_, hmem w⟩, (continuous_subtype_val.comp (e.symm.continuous.comp
    (OnePoint.continuous_coe.comp hz))).subtype_mk _⟩, fun t => ?_, fun t => ?_, fun τ t ht => ?_⟩
  · refine Subtype.ext ?_
    show ((e.symm _ : C) : X) = t
    simp [z, hce]
  · show ((e.symm _ : C) : X) = p
    simp [z, ← h0]
  · show ((e.symm _ : C) : X) = p
    have hc0 : c t = 0 := OnePoint.coe_injective (by
      rw [hce, ← h0]
      exact congrArg e (Subtype.ext ht))
    simp [z, hc0, ← h0]

/-- A set onto which another deforms, keeping it fixed, has the same cohomology. -/
theorem bijective_map_inclusion (h : A ⊆ B) (H : C(unitInterval × B, B))
    (h0 : ∀ b, H (0, b) = b) (h1 : ∀ b : B, (H (1, b) : X) ∈ A)
    (hA : ∀ b : B, (b : X) ∈ A → (H (1, b) : X) = b) (k : ℕ) :
    Function.Bijective (singularCohomologyB.map ℚ ℚ k (inclusionMap h)) := by
  let r : C(B, A) := ⟨fun b => ⟨H (1, b), h1 b⟩,
    (continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine singularCohomologyB.bijective_map_of_homotopyEquiv
    (e := { toFun := inclusionMap h, invFun := r, left_inv := ?_, right_inv := ?_ }) _ rfl k
  · refine (show r.comp (inclusionMap h) = ContinuousMap.id A from ?_) ▸
      ContinuousMap.Homotopic.refl _
    ext a : 1
    exact Subtype.ext (hA _ a.2)
  · refine ContinuousMap.Homotopic.symm ⟨⟨H, h0, fun b => ?_⟩⟩
    exact Subtype.ext rfl

/-- **Two spheres meeting in a point**: in positive degrees the restriction to the two is a
bijection onto pairs of classes. -/
theorem bijective_restrict (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ)
    (hI : S ∩ T = {p}) (eS : S ≃ₜ OnePoint ℂ) (eT : T ≃ₜ OnePoint ℂ)
    (hS0 : ∀ h : p ∈ S, eS ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ))
    (hT0 : ∀ h : p ∈ T, eT ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ)) (k : ℕ) :
    Function.Bijective ((singularCohomologyB.map ℚ ℚ (k + 1) (subsetInclusion S)).prod
      (singularCohomologyB.map ℚ ℚ (k + 1) (subsetInclusion T))) := by
  have hp : p ∈ S ∩ T := hI.ge rfl
  set zS : X := ((eS.symm ∞ : S) : X) with hzS
  set zT : X := ((eT.symm ∞ : T) : X) with hzT
  have hne : ∀ {C : Set X} (e : C ≃ₜ OnePoint ℂ) (h : p ∈ C),
      e ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ) → ((e.symm ∞ : C) : X) ≠ p := fun e h h0 he => by
    have : e (e.symm ∞) = e ⟨p, h⟩ := congrArg e (Subtype.ext he)
    rw [e.apply_symm_apply, h0] at this
    exact OnePoint.infty_ne_coe _ this
  have hpS : zS ≠ p := hne eS hp.1 (hS0 _)
  have hpT : zT ≠ p := hne eT hp.2 (hT0 _)
  have hzTS : zT ∉ S := fun h => hpT (mem_singleton_iff.1 (hI ▸ ⟨h, (eT.symm ∞).2⟩))
  have hzST : zS ∉ T := fun h => hpS (mem_singleton_iff.1 (hI ▸ ⟨(eS.symm ∞).2, h⟩))
  have hclosed : ∀ {C : Set X} (e : C ≃ₜ OnePoint ℂ), IsClosed C →
      IsClosed {((e.symm ∞ : C) : X)} := fun {C} e hC => by
    have : IsClosed ({e.symm ∞} : Set C) := by
      rw [← image_singleton]
      exact e.symm.isClosedMap _ OnePoint.isClosed_infty
    simpa using hC.isClosedMap_subtype_val _ this
  obtain ⟨GS, gS0, gS1, gSp⟩ := exists_scaling eS hp.1 (hS0 _)
  obtain ⟨GT, gT0, gT1, gTp⟩ := exists_scaling eT hp.2 (hT0 _)
  have closedIn : ∀ {Y C D : Set X}, IsClosed C → (∀ y ∈ Y, y ∈ C → y ∈ D) →
      (∀ y ∈ D, y ∈ C) → IsClosed {y : Y | (y : X) ∈ D} := fun {Y C D} hC h h' => by
    have : {y : Y | (y : X) ∈ D} = Subtype.val ⁻¹' C :=
      Set.ext fun y => ⟨h' y, h y y.2⟩
    rw [this]
    exact hC.preimage continuous_subtype_val
  have hSU : S ⊆ S ∪ (T \ {zT}) := subset_union_left
  have hTV : T ⊆ (S \ {zS}) ∪ T := subset_union_right
  have hU : IsOpen (S ∪ (T \ {zT})) := by
    have : S ∪ (T \ {zT}) = ({zT} : Set X)ᶜ := by
      ext y
      rcases hST.ge (mem_univ y) with h | h <;> by_cases hy : y = zT
      all_goals simp_all
    rw [this]; exact (hclosed eT hT).isOpen_compl
  have hV : IsOpen ((S \ {zS}) ∪ T) := by
    have : (S \ {zS}) ∪ T = ({zS} : Set X)ᶜ := by
      ext y
      rcases hST.ge (mem_univ y) with h | h <;> by_cases hy : y = zS
      all_goals simp_all
    rw [this]; exact (hclosed eS hS).isOpen_compl
  have hUV : (S ∪ (T \ {zT})) ∪ ((S \ {zS}) ∪ T) = univ := eq_univ_of_forall fun y => by
    rcases hST.ge (mem_univ y) with h | h
    exacts [Or.inl (Or.inl h), Or.inr (Or.inr h)]
  have bS : ∀ j, Function.Bijective (singularCohomologyB.map ℚ ℚ j (inclusionMap hSU)) := by
    intro j
    obtain ⟨H, hHS, hHT⟩ := exists_glue (A := S) (B := T \ {zT}) (p := p)
      (closedIn hS (fun _ _ h => h) fun _ h => h)
      (closedIn hT (fun y hy h => hy.elim (fun hyS => ⟨h, fun he => hzTS (he ▸ hyS)⟩) id)
        fun _ h => h.1)
      (hI ▸ inter_subset_inter_right _ sdiff_subset) ⟨Prod.snd, continuous_snd⟩ GT
      (fun _ _ h => h) gTp
    refine bijective_map_inclusion hSU H (fun b => Subtype.ext ?_) (fun b => ?_)
      (fun b hb => hHS 1 b hb) j
    · rcases b.2 with h | h
      · exact hHS 0 b h
      · rw [hHT 0 b h, gT0]
    · rcases b.2 with h | h
      · exact (hHS 1 b h).symm ▸ h
      · rw [hHT 1 b h, gT1]; exact hp.1
  have bT : ∀ j, Function.Bijective (singularCohomologyB.map ℚ ℚ j (inclusionMap hTV)) := by
    intro j
    obtain ⟨H, hHS, hHT⟩ := exists_glue (A := S \ {zS}) (B := T) (p := p)
      (closedIn hS (fun y hy h => hy.elim id (fun hyT => ⟨h, fun he => hzST (he ▸ hyT)⟩))
        fun _ h => h.1)
      (closedIn hT (fun _ _ h => h) fun _ h => h)
      (hI ▸ inter_subset_inter_left _ sdiff_subset) GS ⟨Prod.snd, continuous_snd⟩
      gSp (fun _ _ h => h)
    refine bijective_map_inclusion hTV H (fun b => Subtype.ext ?_) (fun b => ?_)
      (fun b hb => hHT 1 b hb) j
    · rcases b.2 with h | h
      · rw [hHS 0 b h, gS0]
      · exact hHT 0 b h
    · rcases b.2 with h | h
      · rw [hHS 1 b h, gS1]; exact hp.2
      · exact (hHT 1 b h).symm ▸ h
  have bI : ∀ j, Function.Bijective
      (singularCohomologyB.map ℚ ℚ j (inclusionMap (inter_subset_inter hSU hTV))) := by
    intro j
    have heq : (S ∪ (T \ {zT})) ∩ ((S \ {zS}) ∪ T) = (S \ {zS}) ∪ (T \ {zT}) := by
      ext y
      by_cases h₁ : y ∈ S <;> by_cases h₂ : y ∈ T
      · obtain rfl : y = p := mem_singleton_iff.1 (hI ▸ ⟨h₁, h₂⟩)
        simp [h₁, h₂, hpS.symm]
      all_goals simp [h₁, h₂]
    obtain ⟨H, hHS, hHT⟩ := exists_glue (A := S \ {zS}) (B := T \ {zT}) (p := p)
      (closedIn hS (fun y hy h => hy.elim id fun hyT =>
        ⟨h, fun he => hzST (he ▸ hyT.1)⟩) fun _ h => h.1)
      (closedIn hT (fun y hy h => hy.elim (fun hyS => ⟨h, fun he => hzTS (he ▸ hyS.1)⟩) id)
        fun _ h => h.1)
      (hI ▸ inter_subset_inter sdiff_subset sdiff_subset) GS GT gSp gTp
    let ι : ↥((S ∪ (T \ {zT})) ∩ ((S \ {zS}) ∪ T)) ≃ₜ ↥((S \ {zS}) ∪ (T \ {zT})) :=
      Homeomorph.setCongr heq
    have key : ∀ b, (H (1, b) : X) = p := fun b => by
      rcases b.2 with h | h
      · rw [hHS 1 b h, gS1]
      · rw [hHT 1 b h, gT1]
    refine bijective_map_inclusion (inter_subset_inter hSU hTV)
      ⟨fun w => ι.symm (H (w.1, ι w.2)), ι.symm.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (ι.continuous.comp continuous_snd)))⟩
      (fun b => ι.symm_apply_eq.2 (Subtype.ext ?_)) (fun b => ?_) (fun b hb => ?_) j
    · rcases (ι b).2 with h | h
      · rw [hHS 0 _ h, gS0]
      · rw [hHT 0 _ h, gT0]
    · show (H (1, ι b) : X) ∈ S ∩ T
      rw [key]; exact hp
    · show (H (1, ι b) : X) = b
      rw [key]; exact (mem_singleton_iff.1 (hI ▸ hb)).symm
  have hsub : Subsingleton ↥(S ∩ T) := by
    rw [hI]; infer_instance
  refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun w => ?_⟩
  · rw [LinearMap.prod_apply, Prod.ext_iff] at hγ
    refine singularCohomologyB.eq_zero_of_thickening hU hV hUV hSU hTV bS bT bI (fun g => ?_) γ
      hγ.1 hγ.2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hconst : ∃ α : singularCohomologyB ℚ S ℚ 0,
          singularCohomologyB.map ℚ ℚ 0 (inclusionMap inter_subset_left) α = g := by
        refine ⟨singularCohomologyB.map ℚ ℚ 0
          (ContinuousMap.const S (⟨p, hp⟩ : ↥(S ∩ T))) g, ?_⟩
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
          show (ContinuousMap.const S (⟨p, hp⟩ : ↥(S ∩ T))).comp (inclusionMap inter_subset_left) =
            ContinuousMap.id _ from ContinuousMap.ext fun _ => Subsingleton.elim _ _,
          singularCohomologyB.map_id, LinearMap.id_apply]
      obtain ⟨α, hα⟩ := hconst
      exact ⟨α, 0, by rw [map_zero, add_zero, hα]⟩
    · have := subsingleton_singularCohomology_of_subsingleton ℚ ↥(S ∩ T) ℚ (n := k) hk.ne'
      exact ⟨0, 0, Subsingleton.elim _ _⟩
  · have := subsingleton_singularCohomology_of_subsingleton ℚ ↥(S ∩ T) ℚ (n := k + 1) k.succ_ne_zero
    obtain ⟨γ, h₁, h₂⟩ := singularCohomologyB.exists_map_eq_of_thickening hU hV hUV hSU hTV
      (bS _) (bT _) (bI _) w.1 w.2 (Subsingleton.elim _ _)
    exact ⟨γ, Prod.ext h₁ h₂⟩

end FurtherTheory.TwoSpheres
