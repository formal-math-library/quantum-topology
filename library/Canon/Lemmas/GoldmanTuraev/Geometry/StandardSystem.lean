/-
Every planar surface has a standard system of loops.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCoordinates
import Canon.Lemmas.GroupTheory.FreeGroupHopfian

/-!
# Standard systems of planar surfaces

The coordinates of the rays give free generators in the classes of the holes whose product, in the
order of the rays, is conjugate to the outer circle.  Conjugating them all makes the product the
outer circle, and moving a factor past its neighbour by conjugation puts the product in the order
of the holes.

## Main results

* `GoldmanTuraev.exists_conj_prod_of_perm`: factors in a new order, by conjugation.
* `GoldmanTuraev.PlanarSurface.exists_isStandardSystem`: a standard system exists.
-/

noncomputable section

namespace GoldmanTuraev

/-- A product may be put in another order by conjugating the factors, which changes neither the
subgroup they generate nor the factors outside the product. -/
theorem exists_conj_prod_of_perm {ι G : Type*} [Group G] {L L' : List ι} (h : L.Perm L') :
    L.Nodup → ∀ γ : ι → G, ∃ γ' : ι → G,
      (∀ i, IsConj (γ i) (γ' i)) ∧ (∀ i, i ∉ L → γ' i = γ i) ∧
        (L'.map γ').prod = (L.map γ).prod ∧
        Set.range γ ⊆ (Subgroup.closure (Set.range γ') : Set G) := by
  classical
  induction h with
  | nil =>
    exact fun _ γ => ⟨γ, fun _ => IsConj.refl _, fun _ _ => rfl, rfl, Subgroup.subset_closure⟩
  | @cons x l l' _ ih =>
    intro hnd γ
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨γ', h1, h2, h3, h4⟩ := ih hl γ
    exact ⟨γ', h1, fun i hi => h2 i fun hil => hi (List.mem_cons_of_mem _ hil),
      by simp [h2 x hx, h3], h4⟩
  | swap x y l =>
    intro hnd γ
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hyx, hyl⟩, hxl, -⟩ := hnd
    refine ⟨Function.update γ y ((γ x)⁻¹ * γ y * γ x), fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · rcases eq_or_ne i y with rfl | hi
      · rw [Function.update_self, isConj_iff]
        exact ⟨(γ x)⁻¹, by rw [inv_inv]⟩
      · rw [Function.update_of_ne hi]
    · exact Function.update_of_ne (fun h => hi (by simp [h])) _ _
    · have hmap : l.map (Function.update γ y ((γ x)⁻¹ * γ y * γ x)) = l.map γ :=
        List.map_congr_left fun i hi => Function.update_of_ne (fun h => hyl (by rwa [← h])) _ _
      simp [Function.update_of_ne (Ne.symm hyx), hmap, ← mul_assoc]
    · rintro _ ⟨i, rfl⟩
      set γ' := Function.update γ y ((γ x)⁻¹ * γ y * γ x)
      have hgen : ∀ j, γ' j ∈ Subgroup.closure (Set.range γ') := fun j =>
        Subgroup.subset_closure ⟨j, rfl⟩
      rcases eq_or_ne i y with rfl | hi
      · have hval : γ i = γ' x * γ' i * (γ' x)⁻¹ := by
          simp [γ', Function.update_of_ne (Ne.symm hyx), mul_assoc]
        rw [hval]
        exact mul_mem (mul_mem (hgen x) (hgen i)) (inv_mem (hgen x))
      · have hval : γ i = γ' i := (Function.update_of_ne hi _ _).symm
        rw [hval]
        exact hgen i
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    intro hnd γ
    obtain ⟨γ', h1, h2, h3, h4⟩ := ih₁ hnd γ
    obtain ⟨γ'', k1, k2, k3, k4⟩ := ih₂ (h₁.nodup_iff.1 hnd) γ'
    exact ⟨γ'', fun i => (h1 i).trans (k1 i),
      fun i hi => (k2 i fun h => hi (h₁.mem_iff.2 h)).trans (h2 i hi), k3.trans h3,
      h4.trans (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 k4))⟩

namespace PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

theorem classOf_eq_of_isConj {a b : P.Pi} (h : IsConj a b) : P.classOf b = P.classOf a := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact Goldman.freeClassOf_conj (FundamentalGroup.toPath c.unop) (FundamentalGroup.toPath a.unop)

/-- **Every planar surface has a standard system.** -/
theorem exists_isStandardSystem : ∃ γ : Fin n → P.Pi, P.IsStandardSystem γ := by
  obtain ⟨rank, e, -, -, hhole, houter, -, -⟩ := exists_rayCoordinates P
  obtain ⟨c, hc⟩ := Goldman.exists_conj_of_freeClassOf_eq houter
  set g : P.Pi := MulOpposite.op (FundamentalGroup.fromPath c)
  set a : Fin n → P.Pi := fun k => MulAut.conj g (e.symm (FreeGroup.of k))
  have ha : (List.ofFn a).prod = P.outerLoop := by
    have hlist : List.ofFn a = (List.ofFn FreeGroup.of).map
        ((MulAut.conj g).toMonoidHom.comp e.symm.toMonoidHom) := by
      rw [List.map_ofFn]
      rfl
    rw [hlist, ← map_list_prod]
    exact MulOpposite.unop_injective (show _ = FundamentalGroup.toPath P.outerLoop.unop from
      hc.symm)
  have hlist : ((List.ofFn rank.symm).map fun i => a (rank i)) = List.ofFn a := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => by simp)
  have hperm : (List.ofFn rank.symm).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 rank.symm.injective)
      (List.nodup_finRange n)).2 fun i => by simpa using ⟨rank i, by simp⟩
  obtain ⟨γ, h1, -, h3, h4⟩ :=
    exists_conj_prod_of_perm hperm (List.nodup_ofFn.2 rank.symm.injective) fun i => a (rank i)
  have hsurj : Function.Surjective (FreeGroup.lift γ) := by
    intro y
    obtain ⟨x, hx⟩ := ((MulAut.conj g).surjective.comp e.symm.surjective) y
    refine MonoidHom.mem_range.1 (FreeGroup.range_lift_eq_closure (f := γ) ▸ hx ▸ ?_)
    clear hx
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      have := h4 ⟨rank.symm k, rfl⟩
      simpa [a] using this
    | inv_of k hk =>
      simp only [Function.comp_apply, map_inv] at hk ⊢
      exact inv_mem hk
    | mul u v hu hv =>
      simp only [Function.comp_apply, map_mul] at hu hv ⊢
      exact mul_mem hu hv
  refine ⟨γ, ⟨?_, hsurj⟩, fun i => ?_, ?_⟩
  · exact Function.Injective.of_comp (f := e) (FreeGroup.injective_of_surjective_endomorphism
      (f := e.toMonoidHom.comp (FreeGroup.lift γ)) (e.surjective.comp hsurj))
  · rw [P.classOf_eq_of_isConj (h1 i), ← hhole i]
    exact P.classOf_eq_of_isConj (isConj_iff.2 ⟨g, rfl⟩)
  · rw [List.ofFn_eq_map, h3, hlist, ha]

end PlanarSurface

end GoldmanTuraev

end
