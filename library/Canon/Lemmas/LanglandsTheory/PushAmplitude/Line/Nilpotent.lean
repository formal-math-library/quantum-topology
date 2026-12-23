import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.ActsInvertibly
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Presentation
import Mathlib.Algebra.Ring.GeomSum

/-!
# Cokernels of `1 - s T` after a functor on which the two actions differ nilpotently

Let `K` be an exact endofunctor of a category with a compact object `O` and an endomorphism `s`.
Suppose that on the classes of `K O` the difference of the action of `s` through `K` and the action
of `s` on the classes is locally nilpotent.  Then `s` acts invertibly on the image under `K` of the
cokernel of `1 - s T` on a sum of copies of `O`: the endomorphism differs from `1 - s T` computed
with the action on classes by a locally nilpotent one.

## Main results

* `LanglandsTheory.LineStep.bijective_one_sub`: the operators.
* `LanglandsTheory.LineStep.actsInvertibly_map_of_nilpotent`: the cokernel.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick

section Operators

variable {V : Type*} [AddCommGroup V]

/-- One minus a locally nilpotent endomorphism is bijective. -/
theorem bijective_one_sub (g : AddMonoid.End V) (hg : ∀ x, ∃ m, (g ^ m) x = 0) :
    Function.Bijective (1 - g : AddMonoid.End V) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := hg x
    have e : g x = x := (sub_eq_zero.1 hx).symm
    have h : ∀ j : ℕ, (g ^ j) x = x := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply, e, ih]
    exact (h m).symm.trans hm
  · obtain ⟨m, hm⟩ := hg x
    refine ⟨(∑ i ∈ Finset.range m, g ^ i) x, ?_⟩
    have e := congrArg (fun φ : AddMonoid.End V => φ x) (mul_neg_geom_sum g m)
    exact e.trans ((AddMonoidHom.sub_apply (1 : AddMonoid.End V) (g ^ m) x).trans
      ((congrArg (x - ·) hm).trans (sub_zero x)))

variable {l r T : AddMonoid.End V} (hlr : Commute l r) (hlT : Commute l T) (hrT : Commute r T)
  (hn : ∀ x, ∃ m, ((r - l) ^ m) x = 0)

include hlr hlT hrT hn

/-- On the kernel and the cokernel of `1 - r T` the endomorphism `l` is bijective. -/
theorem bijective_on_kernel_cokernel {a : AddMonoid.End V} (ha : a = 1 - r * T) :
    ((∀ x, ∃ y z, x = l y + a z) ∧ ∀ x z, l x = a z → ∃ z', x = a z') ∧
      (∀ x, a x = 0 → l x = 0 → x = 0) ∧ ∀ x, a x = 0 → ∃ y, a y = 0 ∧ l y = x := by
  subst ha
  let u : AddMonoid.End V := 1 - (r - l) * T
  have hrl : Commute (r - l) T := hrT.sub_left hlT
  have hu : Function.Bijective u := bijective_one_sub _ fun x => by
    obtain ⟨m, hm⟩ := hn x
    refine ⟨m, ?_⟩
    rw [hrl.mul_pow, (hrl.pow_pow m m).eq, AddMonoid.End.coe_mul, Function.comp_apply, hm, map_zero]
  have hua : Commute u (1 - r * T) := by
    refine (Commute.one_right u).sub_right (((Commute.one_left _).sub_left ?_))
    exact ((Commute.refl r).sub_left hlr).mul_left hrT.symm |>.mul_right
      ((hrl).mul_left (Commute.refl T))
  have key : ∀ w, (1 - r * T) w + l (T w) = u w := fun w => by
    change w - r (T w) + l (T w) = w - (r (T w) - l (T w))
    abel
  have hTu : Commute u T := (Commute.one_left T).sub_left (hrl.mul_left (Commute.refl T))
  have hlu : Commute u l :=
    (Commute.one_left l).sub_left ((hlr.symm.sub_left (Commute.refl l)).mul_left hlT.symm)
  have hla : Commute l (1 - r * T) := (Commute.one_right l).sub_right (hlr.mul_right hlT)
  have hTa : Commute T (1 - r * T) :=
    (Commute.one_right T).sub_right (hrT.symm.mul_right (Commute.refl T))
  refine ⟨⟨fun x => ?_, fun x z h => ?_⟩, fun x h₀ h₁ => ?_, fun x h => ?_⟩
  · obtain ⟨w, rfl⟩ := hu.2 x
    exact ⟨T w, w, by rw [← key w, add_comm]⟩
  · obtain ⟨w, rfl⟩ := hu.2 x
    obtain ⟨z₁, hz⟩ := hu.2 (T z)
    refine ⟨w + z₁, ?_⟩
    rw [map_add, ← key w]
    refine congrArg _ (hu.1 ?_)
    calc u (l (T w)) = l (T (u w)) :=
          ((DFunLike.congr_fun hlu.eq (T w)).trans (congrArg l (DFunLike.congr_fun hTu.eq w)))
      _ = T (l (u w)) := DFunLike.congr_fun hlT.eq _
      _ = T ((1 - r * T) z) := congrArg T h
      _ = (1 - r * T) (T z) := DFunLike.congr_fun hTa.eq z
      _ = u ((1 - r * T) z₁) := by rw [← hz]; exact (DFunLike.congr_fun hua.eq z₁).symm
  · have e : u x = 0 := by
      rw [← key x, h₀, zero_add]
      exact (DFunLike.congr_fun hlT.eq x).trans ((congrArg T h₁).trans (map_zero T))
    exact hu.1 (e.trans (map_zero u).symm)
  · obtain ⟨w, rfl⟩ := hu.2 x
    have hw : (1 - r * T) w = 0 :=
      hu.1 ((DFunLike.congr_fun hua.eq w).trans (h.trans (map_zero u).symm))
    refine ⟨T w, (DFunLike.congr_fun hTa.eq w).symm.trans ((congrArg T hw).trans (map_zero T)), ?_⟩
    rw [← key w, hw, zero_add]

end Operators

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E] {G : D ⥤ E}
  [G.Additive] {U : D} {s : End (G.obj U)} {J : Type w} [HasCoproducts.{w} D]
  [HasCoproducts.{w} E] [PreservesColimitsOfShape (Discrete J) G]

omit [Preadditive D] [G.Additive] in
/-- The difference of the two actions is locally nilpotent on the classes of sums. -/
theorem exists_iterate_eq_zero (hO : factorsFiniteSums.{w} E (G.obj U)) (H : E ⥤ E) [H.Additive]
    [PreservesColimitsOfShape (Discrete J) H]
    (hnil : ∀ x : G.obj U ⟶ H.obj (G.obj U),
      ∃ m, (fun y => y ≫ H.map s - (s : _ ⟶ _) ≫ y)^[m] x = 0)
    {τ : G.obj (∐ fun _ : J => U) ⟶ G.obj (∐ fun _ : J => U)}
    (hτ : ∀ f, G.map f ≫ τ = (s : _ ⟶ _) ≫ G.map f)
    (x : G.obj U ⟶ H.obj (G.obj (∐ fun _ : J => U))) :
    ∃ m, (fun y => y ≫ H.map τ - (s : _ ⟶ _) ≫ y)^[m] x = 0 := by
  classical
  let ι j := H.map (G.map (Sigma.ι (fun _ : J => U) j))
  let e := PreservesCoproduct.iso (G ⋙ H) fun _ : J => U
  obtain ⟨S, hS⟩ := hO (fun _ : J => H.obj (G.obj U)) (x ≫ e.hom)
  let y j := (x ≫ e.hom) ≫ sigmaProj (fun _ : J => H.obj (G.obj U)) j
  have hx : x = ∑ j ∈ S, y j ≫ ι j := by
    rw [← cancel_mono e.hom]
    refine hS.symm.trans ?_
    rw [sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (assoc _ _ _).symm.trans (Eq.trans ?_ (assoc _ _ _).symm)
    refine congrArg (y j ≫ ·) ?_
    rw [← Iso.comp_inv_eq]
    exact ι_comp_sigmaComparison (G ⋙ H) (fun _ : J => U) j
  choose m hm using fun j => hnil (y j)
  let f₀ : (G.obj U ⟶ H.obj (G.obj U)) → _ := fun y => y ≫ H.map s - (s : _ ⟶ _) ≫ y
  let f₁ : (G.obj U ⟶ H.obj (G.obj (∐ fun _ : J => U))) → _ :=
    fun y => y ≫ H.map τ - (s : _ ⟶ _) ≫ y
  have comm : ∀ j z, f₁ (z ≫ ι j) = f₀ z ≫ ι j := fun j z => by
    simp only [f₁, f₀, ι, Preadditive.sub_comp, assoc, ← H.map_comp, hτ]
  have iter : ∀ (n : ℕ) j z, f₁^[n] (z ≫ ι j) = f₀^[n] z ≫ ι j := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro j z
      rw [Function.iterate_succ_apply, comm, ih, Function.iterate_succ_apply]
  refine ⟨S.sup m, ?_⟩
  have hadd : ∀ n, f₁^[n] (∑ j ∈ S, y j ≫ ι j) = ∑ j ∈ S, f₁^[n] (y j ≫ ι j) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      simp only [f₁, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_sub_distrib]
  change f₁^[_] x = 0
  rw [hx, hadd]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := m) hj)
  rw [iter, hd, Function.iterate_add_apply, hm j, Function.iterate_fixed (by simp [f₀]), zero_comp]

omit [Preadditive D] [G.Additive] in
/-- On the classes of the image of a sum, the action of `s` is bijective on the kernel and the
cokernel of the image of `1 - τ T`. -/
theorem bijective_on_classes (hO : factorsFiniteSums.{w} E (G.obj U)) (H : E ⥤ E) [H.Additive]
    [PreservesColimitsOfShape (Discrete J) H]
    (hnil : ∀ x : G.obj U ⟶ H.obj (G.obj U),
      ∃ m, (fun y => y ≫ H.map s - (s : _ ⟶ _) ≫ y)^[m] x = 0)
    {τ : G.obj (∐ fun _ : J => U) ⟶ G.obj (∐ fun _ : J => U)}
    (hτ : ∀ f, G.map f ≫ τ = (s : _ ⟶ _) ≫ G.map f)
    (T : (∐ fun _ : J => U) ⟶ ∐ fun _ : J => U) :
    let a := H.map (𝟙 (G.obj (∐ fun _ : J => U)) - τ ≫ G.map T)
    ((∀ x : G.obj U ⟶ _, ∃ y z, x = (s : _ ⟶ _) ≫ y + z ≫ a) ∧
        ∀ x z, (s : _ ⟶ _) ≫ x = z ≫ a → ∃ z', x = z' ≫ a) ∧
      (∀ x : G.obj U ⟶ _, x ≫ a = 0 → (s : _ ⟶ _) ≫ x = 0 → x = 0) ∧
        ∀ x : G.obj U ⟶ _, x ≫ a = 0 → ∃ y, y ≫ a = 0 ∧ (s : _ ⟶ _) ≫ y = x := by
  have hcomm : τ ≫ G.map T = G.map T ≫ τ := hom_ext_map_ι G fun j => by
    rw [← assoc, hτ, assoc, ← G.map_comp, ← hτ, G.map_comp, assoc]
  let V := G.obj U ⟶ H.obj (G.obj (∐ fun _ : J => U))
  let l : AddMonoid.End V := Preadditive.leftComp _ (s : _ ⟶ _)
  let R (φ : G.obj (∐ fun _ : J => U) ⟶ G.obj (∐ fun _ : J => U)) : AddMonoid.End V :=
    Preadditive.rightComp _ (H.map φ)
  have hlR : ∀ φ, Commute l (R φ) := fun φ => AddMonoidHom.ext fun x => (assoc _ _ _).symm
  refine bijective_on_kernel_cokernel (l := l) (r := R τ) (T := R (G.map T)) (hlR _) (hlR _)
    (AddMonoidHom.ext fun x => ?_) (fun x => ?_) (a := R (𝟙 _ - τ ≫ G.map T))
    (AddMonoidHom.ext fun x => ?_)
  · change (x ≫ H.map (G.map T)) ≫ H.map τ = (x ≫ H.map τ) ≫ H.map (G.map T)
    rw [assoc, assoc, ← H.map_comp, ← H.map_comp, hcomm]
  · obtain ⟨m, hm⟩ := exists_iterate_eq_zero hO H hnil hτ x
    refine ⟨m, ?_⟩
    rw [AddMonoid.End.coe_pow]
    exact hm
  · change x ≫ H.map (𝟙 _ - τ ≫ G.map T) = x - (x ≫ H.map (G.map T)) ≫ H.map τ
    rw [H.map_sub, H.map_id, Preadditive.comp_sub, comp_id, assoc, ← H.map_comp, ← hcomm]

variable [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

omit [Preadditive D] [G.Additive] in
/-- **The coordinate acts invertibly on the image of the cokernel of `1 - τ T`.** -/
theorem actsInvertibly_map_of_nilpotent (hO : factorsFiniteSums.{w} E (G.obj U)) (K : E ⥤ E)
    [K.Additive] [K.CommShift ℤ] [K.IsTriangulated] [PreservesColimitsOfShape (Discrete J) K]
    (hnil : ∀ (n : ℤ) (x : G.obj U ⟶ (K.obj (G.obj U))⟦n⟧),
      ∃ m, (fun y => y ≫ (K.map s)⟦n⟧' - (s : _ ⟶ _) ≫ y)^[m] x = 0)
    {τ : G.obj (∐ fun _ : J => U) ⟶ G.obj (∐ fun _ : J => U)}
    (hτ : ∀ f, G.map f ≫ τ = (s : _ ⟶ _) ≫ G.map f)
    (T : (∐ fun _ : J => U) ⟶ ∐ fun _ : J => U) {N : E} {p : G.obj (∐ fun _ : J => U) ⟶ N}
    {δ : N ⟶ (G.obj (∐ fun _ : J => U))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (𝟙 _ - τ ≫ G.map T) p δ ∈ distTriang E) :
    actsInvertibly s (K.obj N) := fun n => by
  let W := G.obj (∐ fun _ : J => U)
  let a : W ⟶ W := 𝟙 W - τ ≫ G.map T
  let ε := n.negOnePow
  let S := (Triangle.shiftFunctor E n).obj (K.mapTriangle.obj (Triangle.mk a p δ))
  have hS : S ∈ distTriang E := Triangle.shift_distinguished _ (K.map_distinguished _ hT) n
  let a' : (K.obj W)⟦n⟧ ⟶ (K.obj W)⟦n⟧ := (K.map a)⟦n⟧'
  let q : (K.obj W)⟦n⟧ ⟶ (K.obj N)⟦n⟧ := S.mor₂
  let d : (K.obj N)⟦n⟧ ⟶ ((K.obj W)⟦n⟧)⟦(1 : ℤ)⟧ := S.mor₃
  have haq : a' ≫ q = 0 := by
    have e : (ε • a') ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hS
    rwa [Linear.units_smul_comp, smul_eq_zero_iff_eq] at e
  have hda : d ≫ a'⟦(1 : ℤ)⟧' = 0 := by
    have e : d ≫ (ε • a')⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hS
    rwa [Functor.map_units_smul, Linear.comp_units_smul, smul_eq_zero_iff_eq] at e
  have exact₂ : ∀ x : G.obj U ⟶ (K.obj W)⟦n⟧, x ≫ q = 0 → ∃ y, x = y ≫ a' := fun x hx => by
    obtain ⟨(y : G.obj U ⟶ (K.obj W)⟦n⟧), hy⟩ := Triangle.coyoneda_exact₂ _ hS x hx
    replace hy : x = y ≫ (ε • a') := hy
    exact ⟨ε • y, by rw [Linear.units_smul_comp, ← Linear.comp_units_smul]; exact hy⟩
  have exact₁ : ∀ x : G.obj U ⟶ ((K.obj W)⟦n⟧)⟦(1 : ℤ)⟧, x ≫ a'⟦(1 : ℤ)⟧' = 0 →
      ∃ h, x = h ≫ d := fun x hx => Triangle.coyoneda_exact₁ _ hS x (by
    change x ≫ (ε • a')⟦(1 : ℤ)⟧' = 0
    rw [Functor.map_units_smul, Linear.comp_units_smul, hx, smul_zero])
  obtain ⟨⟨hA, hB⟩, -, -⟩ :=
    bijective_on_classes hO (K ⋙ shiftFunctor E n) (hnil n) hτ T
  obtain ⟨-, hC, hD⟩ := bijective_on_classes hO (K ⋙ shiftFunctor E n ⋙ shiftFunctor E (1 : ℤ))
    (fun x => by
      let e : ((K.obj (G.obj U))⟦n⟧)⟦(1 : ℤ)⟧ ≅ (K.obj (G.obj U))⟦n + 1⟧ :=
        ((shiftFunctorAdd E n 1).app _).symm
      obtain ⟨m, hm⟩ := hnil (n + 1) (x ≫ e.hom)
      refine ⟨m, (cancel_mono e.hom).1 (Eq.trans ?_ (hm.trans zero_comp.symm))⟩
      refine (Function.Semiconj.iterate_right (f := fun y => y ≫ e.hom) (fun y => ?_) m).eq x
      change (y ≫ (shiftFunctor E (1 : ℤ)).map ((shiftFunctor E n).map (K.map s)) -
          (s : _ ⟶ _) ≫ y) ≫ e.hom =
        (y ≫ e.hom) ≫ (K.map s)⟦n + 1⟧' - (s : _ ⟶ _) ≫ y ≫ e.hom
      rw [Preadditive.sub_comp, assoc, assoc, assoc]
      exact congrArg (fun v => y ≫ v - _)
        ((shiftFunctorAdd E n 1).inv.naturality (K.map s))) hτ T
  refine ⟨fun h h' hh => sub_eq_zero.1 ?_, fun h => ?_⟩
  · have h₀ : (s : _ ⟶ _) ≫ (h - h') = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.2 hh
    generalize h - h' = z at h₀ ⊢
    obtain ⟨x, rfl⟩ := Triangle.coyoneda_exact₃ _ hS z (hC (z ≫ d)
      ((assoc _ _ _).trans ((congrArg (z ≫ ·) hda).trans comp_zero))
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ d) h₀).trans zero_comp)))
    change (x ≫ q : _ ⟶ _) = 0
    obtain ⟨w, hw⟩ := exact₂ ((s : _ ⟶ _) ≫ x) ((assoc _ _ _).trans h₀)
    obtain ⟨w', rfl⟩ := hB x w hw
    exact (assoc _ _ _).trans ((congrArg (w' ≫ ·) haq).trans comp_zero)
  · obtain ⟨y, hy₀, hy⟩ := hD (h ≫ d) ((assoc _ _ _).trans ((congrArg (h ≫ ·) hda).trans comp_zero))
    obtain ⟨h₁, rfl⟩ := exact₁ y hy₀
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hS (h - (s : _ ⟶ _) ≫ h₁) (by
      change (h - (s : _ ⟶ _) ≫ h₁) ≫ d = 0
      rw [Preadditive.sub_comp, assoc]
      exact sub_eq_zero.2 hy.symm)
    replace hx : h - (s : _ ⟶ _) ≫ h₁ = x ≫ q := hx
    obtain ⟨y, z, rfl⟩ := hA x
    refine ⟨h₁ + y ≫ q, ?_⟩
    change (s : _ ⟶ _) ≫ (h₁ + y ≫ q) = h
    have hz : (z ≫ (K ⋙ shiftFunctor E n).map (𝟙 W - τ ≫ G.map T)) ≫ q = 0 :=
      (assoc _ _ _).trans ((congrArg (z ≫ ·) haq).trans comp_zero)
    replace hx := hx.trans ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg (_ + ·) hz))
    rw [add_zero] at hx
    replace hx := hx.trans (assoc _ _ _)
    rw [Preadditive.comp_add]
    exact (congrArg ((s : _ ⟶ _) ≫ h₁ + ·) hx.symm).trans (add_sub_cancel _ _)

end LanglandsTheory.LineStep
