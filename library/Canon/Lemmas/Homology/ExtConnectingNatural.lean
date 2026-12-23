import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Connecting classes of a short exact sequence of functors

Three exact functors with natural maps `F₁ ⟶ F₂ ⟶ F₃` that give a short exact sequence at each
object, and a short exact sequence of objects, give a diagram of nine terms; the two composites of
its connecting classes add up to zero.

* `ExtExternal.extClass_anticomm`: this anticommutation.
-/

universe w v v₁ u u₁

open CategoryTheory Limits Abelian

noncomputable section

namespace ExtExternal

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u} [Category.{v} D] [Abelian D]
  [HasExt.{w} D] {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₁] [PreservesFiniteColimits F₂] [PreservesFiniteColimits F₃]
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {z : ∀ Y, f.app Y ≫ g.app Y = 0}
  (h : ∀ Y, (ShortComplex.mk (f.app Y) (g.app Y) (z Y)).ShortExact)

omit [HasExt.{w} D] in
/-- A map killed by the second map of a short exact sequence lifts along the first. -/
theorem exists_lift_shortExact {X₁ X₂ X₃ W : D} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {e : a ≫ b = 0}
    (hab : (ShortComplex.mk a b e).ShortExact) (x : W ⟶ X₂) (hx : x ≫ b = 0) :
    ∃ y, y ≫ a = x := by
  have := hab.mono_f
  exact ⟨hab.exact.lift x hx, hab.exact.lift_f x hx⟩

include h

/-- The connecting classes in the two variables anticommute. -/
theorem extClass_anticomm {T : ShortComplex C} (hT : T.ShortExact) :
    Ext.comp (X := F₃.obj T.X₃) (Y := F₁.obj T.X₃) (Z := F₁.obj T.X₁)
        (h T.X₃).extClass (hT.map_of_exact F₁).extClass (rfl : 1 + 1 = 2) +
      Ext.comp (X := F₃.obj T.X₃) (Y := F₃.obj T.X₁) (Z := F₁.obj T.X₁)
        (hT.map_of_exact F₃).extClass (h T.X₁).extClass rfl = 0 := by
  have := hT.mono_f
  have := hT.epi_g
  let φ : F₂.obj T.X₂ ⟶ F₃.obj T.X₃ :=
    g.app T.X₂ ≫ F₃.map T.g
  have hg (Y : C) : Epi (g.app Y) := (h Y).epi_g
  have hf (Y : C) : Mono (f.app Y) := (h Y).mono_f
  have hfg (Y : C) : f.app Y ≫ g.app Y = 0 :=
    z Y
  have hfgT (X : C ⥤ D) [X.Additive] : X.map T.f ≫ X.map T.g = 0 := (T.map X).zero
  have hφ : Epi φ := inferInstanceAs (Epi (g.app T.X₂ ≫ F₃.map T.g))
  have hε : (ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)).ShortExact :=
    { exact := ShortComplex.exact_kernel φ }
  have hSY (Y : C) :
      (ShortComplex.mk (f.app Y) (g.app Y) (hfg Y)).ShortExact :=
    h Y
  have hTX (X : C ⥤ D) [X.Additive] [PreservesFiniteLimits X] [PreservesFiniteColimits X] :
      (ShortComplex.mk (X.map T.f) (X.map T.g) (hfgT X)).ShortExact :=
    hT.map_of_exact X
  obtain ⟨p₁, hp₁⟩ := exists_lift_shortExact (hSY T.X₃) (kernel.ι φ ≫ F₂.map T.g)
    (by rw [Category.assoc, NatTrans.naturality]; exact kernel.condition φ)
  obtain ⟨p₂, hp₂⟩ := exists_lift_shortExact (hTX F₃) (kernel.ι φ ≫ g.app T.X₂)
    ((Category.assoc _ _ _).trans (kernel.condition φ))
  let i₁ : F₁.obj T.X₂ ⟶ kernel φ := kernel.lift φ (f.app T.X₂)
    (by simp only [φ, reassoc_of% hfg T.X₂, zero_comp])
  let i₂ : F₂.obj T.X₁ ⟶ kernel φ := kernel.lift φ (F₂.map T.f)
    (by simp only [φ, NatTrans.naturality_assoc, hfgT, comp_zero])
  let j : F₁.obj T.X₁ ⟶ kernel φ := f.app T.X₁ ≫ i₂
  let π : kernel φ ⟶ F₁.obj T.X₃ ⊞ F₃.obj T.X₁ := biprod.lift p₁ p₂
  have hi₁ : i₁ ≫ π = F₁.map T.g ≫ biprod.inl := by
    apply biprod.hom_ext <;> simp only [π, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.inl_fst, biprod.inl_snd, Category.comp_id, comp_zero]
    · rw [← cancel_mono (f.app T.X₃), Category.assoc, hp₁, kernel.lift_ι_assoc,
        NatTrans.naturality]
    · rw [← cancel_mono (F₃.map T.f), Category.assoc, hp₂, kernel.lift_ι_assoc,
        hfg, zero_comp]
  have hi₂ : i₂ ≫ π = g.app T.X₁ ≫ biprod.inr := by
    apply biprod.hom_ext <;> simp only [π, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.inr_fst, biprod.inr_snd, Category.comp_id, comp_zero]
    · rw [← cancel_mono (f.app T.X₃), Category.assoc, hp₁, kernel.lift_ι_assoc,
        hfgT, zero_comp]
    · rw [← cancel_mono (F₃.map T.f), Category.assoc, hp₂, kernel.lift_ι_assoc,
        NatTrans.naturality]
  have hj : j ≫ π = 0 := by rw [Category.assoc, hi₂, reassoc_of% hfg T.X₁, zero_comp]
  have hη : (ShortComplex.mk j π hj).ShortExact := by
    have : Mono j := by
      have : Mono i₂ := mono_of_mono_fac (kernel.lift_ι φ _ _)
      exact mono_comp _ _
    have : Epi π := by
      have : Epi (biprod.map (F₁.map T.g) (g.app T.X₁)) := inferInstance
      refine epi_of_epi_fac (f := biprod.desc i₁ i₂)
        (h := biprod.map (F₁.map T.g) (g.app T.X₁)) ?_
      apply biprod.hom_ext' <;> simp [hi₁, hi₂]
    refine { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' j hj
      fun {A} x hx => ?_) }
    have h₁ : x ≫ p₁ = 0 := by simpa [π] using congrArg (· ≫ biprod.fst) hx
    have h₂ : x ≫ p₂ = 0 := by simpa [π] using congrArg (· ≫ biprod.snd) hx
    have := (hTX F₂).mono_f
    let y := (hTX F₂).exact.lift (x ≫ kernel.ι φ)
      (by rw [Category.assoc, ← hp₁, reassoc_of% h₁, zero_comp])
    have hy : y ≫ F₂.map T.f = x ≫ kernel.ι φ := (hTX F₂).exact.lift_f _ _
    have hy₀ : y ≫ g.app T.X₁ = 0 := by
      rw [← cancel_mono (F₃.map T.f), Category.assoc, ← NatTrans.naturality,
        reassoc_of% hy, ← hp₂, reassoc_of% h₂, zero_comp]
    have := (hSY T.X₁).mono_f
    refine ⟨(hSY T.X₁).exact.lift y hy₀, (cancel_mono (kernel.ι φ)).1 ?_⟩
    simp only [j, i₂, Category.assoc, kernel.lift_ι]
    rw [← hy]
    exact (reassoc_of% ((hSY T.X₁).exact.lift_f y hy₀)) _
  have e₁ : hε.extClass.comp (Ext.mk₀ p₁) (add_zero 1) = (h T.X₃).extClass := by
    refine (ShortComplex.ShortExact.extClass_naturality hε
      (h T.X₃) (ShortComplex.homMk p₁
        (F₂.map T.g) (𝟙 _) hp₁ ?_)).trans (Ext.mk₀_id_comp _)
    exact (g.naturality T.g).trans (Category.comp_id _).symm
  have e₂ : hε.extClass.comp (Ext.mk₀ p₂) (add_zero 1) = (hT.map_of_exact F₃).extClass :=
    (ShortComplex.ShortExact.extClass_naturality hε
      (hT.map_of_exact F₃) (ShortComplex.homMk p₂
        (g.app T.X₂) (𝟙 _) hp₂ (Category.comp_id _).symm)).trans (Ext.mk₀_id_comp _)
  have f₁ : (Ext.mk₀ biprod.inl).comp hη.extClass (zero_add 1) = (hT.map_of_exact F₁).extClass := by
    refine (ShortComplex.ShortExact.extClass_naturality (hT.map_of_exact F₁) hη
      (ShortComplex.homMk (𝟙 _) i₁ biprod.inl ?_ hi₁)).symm.trans (Ext.comp_mk₀_id _)
    refine (Category.id_comp _).trans ((cancel_mono (kernel.ι φ)).1 ?_)
    simp only [j, i₁, i₂, Category.assoc, kernel.lift_ι]
    exact ((Category.assoc _ _ _).trans ((congrArg (F₁.map T.f ≫ ·)
      (kernel.lift_ι φ _ _)).trans (f.naturality T.f))).symm
  have f₂ : (Ext.mk₀ biprod.inr).comp hη.extClass (zero_add 1) = (h T.X₁).extClass :=
    (ShortComplex.ShortExact.extClass_naturality (h T.X₁) hη
      (ShortComplex.homMk (𝟙 _) i₂ biprod.inr (Category.id_comp _) hi₂)).symm.trans
      (Ext.comp_mk₀_id _)
  have h0 : hε.extClass.comp
      ((Ext.mk₀ (p₁ ≫ biprod.inl + p₂ ≫ biprod.inr)).comp hη.extClass (zero_add 1)) rfl = 0 := by
    rw [← biprod.lift_eq]
    exact (congrArg (fun z => hε.extClass.comp z rfl) hη.comp_extClass).trans
      (Ext.comp_zero _ _ _ _ _)
  rw [Ext.mk₀_add, Ext.add_comp, Ext.comp_add, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀] at h0
  refine Eq.trans ?_ h0
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg₂ (fun a b => Ext.comp a b rfl) e₁ f₁).symm.trans ?_
    rw [Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (fun b => hε.extClass.comp b rfl)
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
  · refine (congrArg₂ (fun a b => Ext.comp a b rfl) e₂ f₂).symm.trans ?_
    rw [Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (fun b => hε.extClass.comp b rfl)
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

end ExtExternal

end
