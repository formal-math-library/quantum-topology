import Canon.LanglandsStatement.SupportedExt

/-!
# Extensions with supports in the whole space

Extension by zero on the whole space changes nothing, and in dimension zero the dual extensions
with supports in the whole space of a non-zero object are non-zero.
-/

namespace LanglandsStatement

universe t w v u u₀

open CategoryTheory Abelian Limits TopologicalSpace Opposite

section Univ

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (M : SheafOfModules.{u} R)

/-- Sections that are locally zero are zero. -/
theorem section_eq_zero_of_locally (W : Opens X) (s : M.val.obj (op W))
    (h : ∀ x ∈ W, ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧ restrictSection M hV s = 0) : s = 0 := by
  choose V hV hxV hs using h
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun x : W => V x.1 x.2) W (fun x => homOfLE (hV x.1 x.2)) ?_ s 0 ?_
  · intro x hx
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV x hx⟩
  · intro x
    exact (hs x.1 x.2).trans (map_zero _).symm

/-- Only zero is supported in the empty open. -/
theorem eq_zero_of_mem_supportedIn_bot {W : Opens X} {s : M.val.obj (op W)}
    (hs : s ∈ (supportedInSubmodule M ⊥).obj (op W)) : s = 0 :=
  section_eq_zero_of_locally M W s fun x hx => hs x hx (by simp)

/-- Extension by zero on the whole space changes nothing. -/
theorem isIso_π_extendByZero_univ :
    IsIso (cokernel.π (sectionsSupportedInOfLE M
      (exteriorOpens_le (IsClosed.isLocallyClosed (isClosed_univ (X := X)))))) := by
  have hz : sectionsSupportedInOfLE M
      (exteriorOpens_le (IsClosed.isLocallyClosed (isClosed_univ (X := X)))) = 0 := by
    apply SheafOfModules.hom_ext
    ext W s
    obtain ⟨W⟩ := W
    refine Subtype.ext (eq_zero_of_mem_supportedIn_bot M (s := s.1) ?_)
    convert s.2 using 2
    congr 1
    ext x
    simp [exteriorOpens]
  rw [hz]
  infer_instance

end Univ

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Composition in integer degrees is the composition of extensions. -/
theorem intExt_comp_apply (O M : C) (p q r : ℕ) (h : (p : ℤ) + q = r)
    (a : IntExt O M (p : ℤ)) (b : IntExt M O (q : ℤ)) :
    IntExt.comp (k := k) O M p q r h a b =
      (a ⟨p, rfl⟩).comp (b ⟨q, rfl⟩) (show p + q = r by omega) := by
  simp [IntExt.comp]

/-- The composite in degree zero is the composite of extensions of degree zero. -/
theorem intExt_comp_zero (O M : C) {p q : ℤ} {r : ℕ} (hr : r = 0) (h : p + q = r) (hp : p = 0)
    (hq : q = 0) (a : IntExt O M p) (b : IntExt M O q) :
    IntExt.comp (k := k) O M p q r h a b =
      cast (congrArg (Ext O O) hr.symm)
        ((a ⟨0, hp.symm⟩).comp (b ⟨0, hq.symm⟩) (zero_add 0)) := by
  subst hr hp hq
  exact intExt_comp_apply O M 0 0 0 h a b

section Supported

variable {T : TopCat.{u₀}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u₀}}

/-- Restricting to the whole space is an isomorphism. -/
theorem isIso_restrictToClosed_univ (M : SheafOfModules.{u₀} R) :
    IsIso (restrictToClosed M (isClosed_univ (X := T))) := by
  have hπ : IsIso (Limits.cokernel.π (sectionsSupportedInOfLE M
      (exteriorOpens_le (isClosed_univ (X := T)).isLocallyClosed))) :=
    isIso_π_extendByZero_univ M
  have : IsIso (toSectionsSupportedIn M
      (U := coborderOpens (isClosed_univ (X := T)).isLocallyClosed)
      (fun x => by simp [coborderOpens, coborder_eq_univ_iff.2 isClosed_univ])) :=
    ⟨sectionsSupportedInι _ _, rfl, rfl⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this hπ

variable [Linear k (SheafOfModules.{u₀} R)] [HasExt.{w} (SheafOfModules.{u₀} R)]

/-- In dimension zero a non-zero object has a non-zero class in the dual extensions with supports
in the whole space, so these are not trivial. -/
theorem supportDual_univ_ofExt_ne_zero {O : SheafOfModules.{u₀} R} (hO : 𝟙 O ≠ 0) :
    ∃ a, SupportDual.ofExt (k := k) O O (isClosed_univ (X := T)) 0 0 a ≠ 0 := by
  have := isIso_restrictToClosed_univ O
  set r := restrictToClosed O (isClosed_univ (X := T))
  obtain ⟨a, ha⟩ : ∃ a : IntExt O O (((0 : ℕ) : ℤ) + 0), a ⟨0, by simp⟩ = Ext.mk₀ (𝟙 O) :=
    ⟨fun m => cast (congrArg (Ext _ _) (show 0 = m.1 by have := m.2; omega)) (Ext.mk₀ (𝟙 _)), rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : IntExt ((extendByZero (isClosed_univ (X := T)).isLocallyClosed).obj O) O
      (((0 : ℕ) : ℤ) - 0), b ⟨0, by simp⟩ = Ext.mk₀ (inv r) :=
    ⟨fun m => cast (congrArg (Ext _ _) (show 0 = m.1 by have := m.2; omega)) (Ext.mk₀ (inv r)), rfl⟩
  refine ⟨a, fun h => hO ?_⟩
  have h0 : IntExt.comp (k := k) O O (((0 : ℕ) : ℤ) + 0) (((0 : ℕ) : ℤ) - 0) (2 * 0) (by simp) a
      (IntExt.precomp (k := k) r O _ b) = 0 :=
    LinearMap.congr_fun h b
  rw [intExt_comp_zero _ _ (mul_zero 2) _ (by simp) (by simp), ha] at h0
  have hp : IntExt.precomp (k := k) r O _ b ⟨0, by simp⟩ =
      (Ext.mk₀ r).comp (b ⟨0, by simp⟩) (zero_add 0) := rfl
  rw [hp, hb, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.mk₀_comp_mk₀, Category.id_comp] at h0
  exact (Ext.mk₀_bijective _ _).1 (Eq.trans h0 (Ext.mk₀_zero ..).symm)

end Supported

end LanglandsStatement
