import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Multiplicity
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.SemisimpleAbelian.Schur

/-!
# Finite-dimensional presheaves on finite semisimple categories are representable

Let `C` be a finite semisimple category over an algebraically closed field.  A linear presheaf on
`C` with finite-dimensional values is represented by the sum of the simple objects, each as often
as the dimension of the value there.

* `exists_representing`: a representing object with its universal element.
-/

universe w v u w'

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite semisimple category has a finite family of simple objects, no two of them
isomorphic, that represents every simple object. -/
theorem exists_skeleton_simple (h : Linear.IsFiniteSemisimple k C) :
    ∃ s : Finset C, (∀ S ∈ s, Simple S) ∧
      (∀ S ∈ s, ∀ T ∈ s, Nonempty (S ≅ T) → S = T) ∧
      ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S) := by
  classical
  obtain ⟨s, hs⟩ := h.2.2
  have hex : ∃ n : ℕ, ∃ s : Finset C, s.card = n ∧ (∀ S ∈ s, Simple S) ∧
      ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S) := by
    refine ⟨_, s.filter fun S => Simple S, rfl, fun S hS => (Finset.mem_filter.1 hS).2,
      fun T hT => ?_⟩
    obtain ⟨S, hS, ⟨e⟩⟩ := hs T hT
    exact ⟨S, Finset.mem_filter.2 ⟨hS, Simple.of_iso e.symm⟩, ⟨e⟩⟩
  obtain ⟨t, ht, hsimple, hall⟩ := Nat.find_spec hex
  refine ⟨t, hsimple, fun S hS T hT ⟨e⟩ => ?_, hall⟩
  by_contra hne
  refine Nat.find_min hex (m := (t.erase S).card)
    (ht ▸ Finset.card_erase_lt_of_mem hS) ⟨t.erase S, rfl,
      fun X hX => hsimple X (Finset.mem_of_mem_erase hX), fun X hX => ?_⟩
  obtain ⟨Y, hY, ⟨f⟩⟩ := hall X hX
  by_cases hYS : Y = S
  · subst hYS
    exact ⟨T, Finset.mem_erase.2 ⟨fun h' => hne h'.symm, hT⟩, ⟨f ≪≫ e⟩⟩
  · exact ⟨Y, Finset.mem_erase.2 ⟨hYS, hY⟩, ⟨f⟩⟩

variable (V : C → Type w') [∀ X, AddCommGroup (V X)] [∀ X, Module k (V X)]
  [∀ X, FiniteDimensional k (V X)]

/-- **A linear presheaf with finite-dimensional values on a finite semisimple category over an
algebraically closed field is representable.** -/
theorem exists_representing [IsAlgClosed k] (h : Linear.IsFiniteSemisimple k C)
    (act : ∀ {X Y : C}, (X ⟶ Y) →ₗ[k] V Y →ₗ[k] V X)
    (act_id : ∀ (X : C) (a : V X), act (𝟙 X) a = a)
    (act_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : V Z), act (f ≫ g) a = act f (act g a)) :
    ∃ (J : C) (u : V J), ∀ X : C, Function.Bijective fun f : X ⟶ J => act f u := by
  classical
  have := h.1
  obtain ⟨s, hsimple, hiso, hall⟩ := exists_skeleton_simple h
  let ι := Σ S : s, Fin (Module.finrank k (V S.1))
  let F : ι → C := fun i => i.1.1
  let b (S : s) := Module.finBasis k (V S.1)
  let J : C := ⨁ F
  obtain ⟨u, hu⟩ : ∃ u : V J, ∀ i : ι, act (biproduct.ι F i) u = b i.1 i.2 := by
    refine ⟨∑ i : ι, act (biproduct.π F i) (b i.1 i.2), fun i => ?_⟩
    simp only [map_sum, ← act_comp]
    rw [Finset.sum_eq_single i]
    · rw [biproduct.ι_π_self, act_id]
    · intro j _ hj
      rw [biproduct.ι_π_ne F hj.symm, map_zero, LinearMap.zero_apply]
    · simp
  -- the case of a member of the family
  have hS (S : s) : Function.Bijective fun f : S.1 ⟶ J => act f u := by
    have := hsimple S.1 S.2
    have hzero (T : s) (hT : T ≠ S) (f : S.1 ⟶ T.1) : f = 0 := by
      by_contra hf
      have := hsimple T.1 T.2
      have := h.isIso_of_ne_zero hf
      exact hT (Subtype.ext (hiso _ T.2 _ S.2 ⟨(asIso f).symm⟩))
    have hend (f : S.1 ⟶ S.1) : ∃ c : k, f = c • 𝟙 S.1 :=
      SemisimpleAbelian.exists_smul_id_of_division k
        (fun f => (eq_or_ne f 0).imp_right h.isIso_of_ne_zero) (h.2.1 _ _) f
    have hdec (f : S.1 ⟶ J) : ∃ c : Fin (Module.finrank k (V S.1)) → k,
        f = ∑ j, c j • biproduct.ι F ⟨S, j⟩ := by
      choose c hc using fun j => hend (f ≫ biproduct.π F ⟨S, j⟩)
      refine ⟨c, biproduct.hom_ext _ _ fun i => ?_⟩
      obtain ⟨T, j⟩ := i
      by_cases hT : T = S
      · subst hT
        rw [hc j, Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Linear.smul_comp, biproduct.ι_π_self]
        · intro l _ hl
          rw [Linear.smul_comp, biproduct.ι_π_ne F (fun h' => hl ?_), smul_zero]
          simpa [ι] using h'
        · simp
      · exact (hzero T hT _).trans (hzero T hT _).symm
    have hact (c : Fin (Module.finrank k (V S.1)) → k) :
        act (∑ j, c j • biproduct.ι F ⟨S, j⟩) u = ∑ j, c j • b S j := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, LinearMap.smul_apply]
        exact congrArg (c j • ·) (hu ⟨S, j⟩)
    refine ⟨fun f g hfg => ?_, fun a => ?_⟩
    · obtain ⟨c, rfl⟩ := hdec f
      obtain ⟨d, rfl⟩ := hdec g
      have hcd : ∑ j, c j • b S j = ∑ j, d j • b S j := (hact c).symm.trans (hfg.trans (hact d))
      have hcd' := congrArg (b S).equivFun hcd
      rw [← (b S).equivFun_symm_apply, ← (b S).equivFun_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcd'
      rw [hcd']
    · exact ⟨∑ j, (b S).repr a j • biproduct.ι F ⟨S, j⟩, (hact _).trans ((b S).sum_repr a)⟩
  -- the case of a simple object
  have hT (T : C) [Simple T] : Function.Bijective fun f : T ⟶ J => act f u := by
    obtain ⟨S, hSs, ⟨e⟩⟩ := hall T inferInstance
    refine ⟨fun f g hfg => ?_, fun a => ?_⟩
    · refine (cancel_epi e.inv).1 ((hS ⟨S, hSs⟩).1 ?_)
      change act _ u = act _ u
      rw [act_comp, act_comp]
      exact congrArg (act e.inv) hfg
    · obtain ⟨f, hf⟩ := (hS ⟨S, hSs⟩).2 (act e.inv a)
      refine ⟨e.hom ≫ f, ?_⟩
      change act _ u = a
      rw [act_comp]
      exact (congrArg (act e.hom) hf).trans (by rw [← act_comp, e.hom_inv_id, act_id])
  -- the general case
  refine ⟨J, u, fun X => ?_⟩
  obtain ⟨n, T, c, hTs, ⟨hc⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  have htot : ∑ j, (e.inv ≫ c.π j) ≫ c.ι j ≫ e.hom = 𝟙 X := by
    calc ∑ j, (e.inv ≫ c.π j) ≫ c.ι j ≫ e.hom = e.inv ≫ (∑ j, c.π j ≫ c.ι j) ≫ e.hom := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by rw [IsBilimit.total hc]; simp
  refine ⟨fun f g hfg => ?_, fun a => ?_⟩
  · have hj (j : Fin n) : (c.ι j ≫ e.hom) ≫ f = (c.ι j ≫ e.hom) ≫ g := by
      have := hTs j
      refine (hT (T j)).1 ?_
      change act _ u = act _ u
      rw [act_comp _ f, act_comp _ g]
      exact congrArg (act (c.ι j ≫ e.hom)) hfg
    rw [← Category.id_comp f, ← Category.id_comp g, ← htot, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Category.assoc _ _ f, Category.assoc _ _ g, hj]
  · have hj (j : Fin n) : ∃ f : T j ⟶ J, act f u = act (c.ι j ≫ e.hom) a :=
      have := hTs j
      (hT (T j)).2 _
    choose f hf using hj
    refine ⟨∑ j, (e.inv ≫ c.π j) ≫ f j, ?_⟩
    change act _ u = a
    calc act (∑ j, (e.inv ≫ c.π j) ≫ f j) u
        = ∑ j, act (e.inv ≫ c.π j) (act (f j) u) := by
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun j _ => act_comp _ _ _
      _ = act (∑ j, (e.inv ≫ c.π j) ≫ c.ι j ≫ e.hom) a := by
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [hf, ← act_comp]
      _ = a := by rw [htot, act_id]

end FurtherProofs.MultifusionClassification
