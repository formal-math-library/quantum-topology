import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap

/-!
# Germs in given submodules and the degree of cup product on the Satake category

Germs with representatives in given submodules vanish exactly when these submodules vanish at
arbitrarily high levels, if the transition maps are eventually injective and preserve them; a
natural map which raises the degree at every level raises it on germs. So cup product by the
class of degree `a` raises the degree of cohomology on the Satake category by `a`.

## Main results

* `LanglandsSatake.germsIn_ne_bot`, `LanglandsSatake.exists_ne_bot_of_germsIn_ne_bot`.
* `LanglandsSatake.classCupMap_mem_part`: cup product raises the degree.
-/

noncomputable section

universe t w v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

section Germs

open StableSystemCat

variable {C : ℕ → Type v} [∀ n, Category.{w} (C n)]
  [∀ n, Preadditive (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} {A : StableSystem F}
  {S : ∀ n, Submodule k ((H n).obj (A.obj n))}

/-- If some germ in the submodules is not zero, then they are non-zero beyond every level. -/
theorem exists_ne_bot_of_germsIn_ne_bot (h : germsIn H τ A S ≠ ⊥) (m : ℕ) :
    ∃ n, m ≤ n ∧ S n ≠ ⊥ := by
  by_contra hne
  push Not at hne
  refine h (eq_bot_iff.2 fun z hz => ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m', hx⟩ := mk_mem_germsIn_iff.1 hz
  exact germ_eq_zero_iff.2 ⟨max m m', fun n hn => (Submodule.mem_bot k).1
    (hne n ((le_max_left _ _).trans hn) ▸ hx n ((le_max_right _ _).trans hn))⟩

/-- If from a level on the transitions are injective and preserve the submodules and the one of
that level is not zero, then some germ in them is not zero. -/
theorem germsIn_ne_bot {m : ℕ} (hm : A.start ≤ m)
    (hinj : ∀ n, m ≤ n → ∀ h, Function.Injective (transition H τ A n h).hom)
    (hS : ∀ n, m ≤ n → ∀ h, ∀ x ∈ S n, (transition H τ A n h).hom x ∈ S (n + 1))
    (hne : S m ≠ ⊥) : germsIn H τ A S ≠ ⊥ := by
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hspread : ∀ n, m ≤ n → spread H τ A m y n ∈ S n ∧ spread H τ A m y n ≠ 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [spread_self]; exact ⟨hy, hy0⟩
    | succ n hn ih =>
      rw [spread_succ H τ A _ hn (hm.trans hn)]
      exact ⟨hS n hn _ _ ih.1, fun h0 => ih.2 (hinj n hn _ (h0.trans (map_zero _).symm))⟩
  refine (Submodule.ne_bot_iff _).2 ⟨spreadGerm H τ A hm y,
    mk_mem_germsIn_iff.2 ⟨m, fun n hn => (hspread n hn).1⟩, fun h0 => ?_⟩
  obtain ⟨m', hm'⟩ := germ_eq_zero_iff.1 h0
  exact (hspread (max m m') (le_max_left _ _)).2 (hm' _ (le_max_right _ _))

/-- A natural map of the descended functors takes germs in given submodules to germs in those
which receive them at every level. -/
theorem descendMap_mem_germsIn {R : Type*} [CommRing R] [∀ n, Linear R (C n)]
    [∀ n, (F n).Linear R] {H' : ∀ n, C n ⥤ ModuleCat.{t} k}
    {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)} (η : ∀ n, H n ⟶ H' n)
    (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    {S' : ∀ n, Submodule k ((H' n).obj (A.obj n))}
    (hS : ∀ n, ∀ x ∈ S n, ((η n).app (A.obj n)).hom x ∈ S' n)
    {z : Germ H τ A} (hz : z ∈ germsIn H τ A S) :
    ((descendMap (R := R) η hη).app A).hom z ∈ germsIn H' τ' A S' := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, hy⟩ := mk_mem_germsIn_iff.1 hz
  exact mk_mem_germsIn_iff.2 ⟨m, fun n hn => hS n _ (hy n hn)⟩

/-- Read on a composite with the descended functor, a natural map which raises the degree by `a`
at every level raises the degree of germs by `a`. -/
theorem whiskerLeft_descendMap_mem_part {R : Type*} [CommRing R] [∀ n, Linear R (C n)]
    [∀ n, (F n).Linear R] {D : Type*} [Category D] (G : D ⥤ StableSystemCat R F)
    (g : ∀ n, (H n).Grading ℤ)
    (hg : ∀ n (Y : C n) (i : ℤ) (x : (H n).obj Y),
      x ∈ (g n).part Y i → ((τ n).app Y).hom x ∈ (g (n + 1)).part ((F n).obj Y) i)
    (η : ∀ n, H n ⟶ H n)
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))) (a : ℤ)
    (hdeg : ∀ n (Y : C n) (i : ℤ) (x : (H n).obj Y),
      x ∈ (g n).part Y i → ((η n).app Y).hom x ∈ (g n).part Y (i + a))
    (B : D) (e : ℤ) {z : (G ⋙ descend (R := R) H τ).obj B}
    (hz : z ∈ ((descendGrading (R := R) H τ g hg).precomp G).part B e) :
    ((Functor.whiskerLeft G (descendMap (R := R) η hη)).app B).hom z ∈
      ((descendGrading (R := R) H τ g hg).precomp G).part B (e + a) :=
  descendMap_mem_germsIn (R := R) η hη (fun n y hy => hdeg n _ e y hy) hz

/-- That a natural map raises the degree by `a` passes to equal functors, gradings and maps. -/
theorem raises_of_heq {D : Type*} [Category D] {Φ Φ' : D ⥤ ModuleCat.{t} k}
    {gr' : Φ'.Grading ℤ} {η' : Φ' ⟶ Φ'} {a : ℤ}
    (h : ∀ (B : D) (e : ℤ) (z : Φ'.obj B),
      z ∈ gr'.part B e → (η'.app B).hom z ∈ gr'.part B (e + a))
    {gr : Φ.Grading ℤ} {η : Φ ⟶ Φ} (hΦ : Φ = Φ') (hgr : HEq gr gr') (hη : HEq η η') :
    ∀ (B : D) (e : ℤ) (z : Φ.obj B), z ∈ gr.part B e → (η.app B).hom z ∈ gr.part B (e + a) := by
  subst hΦ
  cases hgr
  cases hη
  exact h

/-- Read on a composite with the descended functor: the germs in submodules which from a level on
are non-zero exactly under a condition, and are preserved by injective transitions, are non-zero
exactly under that condition. -/
theorem germsInPrecomp_ne_bot_iff {R : Type*} [CommRing R] [∀ n, Linear R (C n)]
    [∀ n, (F n).Linear R] {D : Type*} [Category D] (G : D ⥤ StableSystemCat R F) (B : D)
    {S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj B) n))} {m : ℕ}
    (hm : StableSystem.start (G.obj B) ≤ m)
    (hinj : ∀ n, m ≤ n → ∀ h, Function.Injective (transition H τ (G.obj B) n h).hom)
    (hS : ∀ n, m ≤ n → ∀ h, ∀ x ∈ S n, (transition H τ (G.obj B) n h).hom x ∈ S (n + 1))
    {p : Prop} (hlev : ∀ n, m ≤ n → (S n ≠ ⊥ ↔ p)) :
    germsInPrecomp (R := R) H τ G B S ≠ ⊥ ↔ p := by
  refine ⟨fun h => ?_, fun h => germsIn_ne_bot hm hinj hS ((hlev m le_rfl).2 h)⟩
  obtain ⟨n, hn, hne⟩ := exists_ne_bot_of_germsIn_ne_bot h m
  exact (hlev n hn).1 hne

end Germs

section Cup

open LanglandsStatement LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- The map of sums given by maps raising the index by `a` takes the part of degree `e` to that of
degree `e + a`. -/
theorem integerSumShift_mem_part {R : Type t} [CommRing R] {C : Type v} [Category.{w} C]
    {F : ℤ → C ⥤ ModuleCat.{t} R} (a : ℤ) (η : ∀ e, F e ⟶ F (e + a)) {M : C} {e : ℤ}
    {x : (Functor.integerSum F).obj M} (hx : x ∈ (Functor.integerSumGrading F).part M e) :
    ((Functor.integerSumShift a η).app M).hom x ∈ (Functor.integerSumGrading F).part M (e + a) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨((η e).app M).hom y, (Functor.integerSumShiftApp_lof a η M e y).symm⟩

omit [IsAlgClosed k] in
/-- Cup product by a class of degree `a` takes the part of degree `e` to that of degree `e + a`. -/
theorem pointPushforwardCup_mem_part {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {a : ℕ}
    (c : Abelian.Ext (structureModule Z) (structureModule Z) a)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} {e : ℤ}
    {x : (totalPointPushforward Z).obj M} (hx : x ∈ (totalPointPushforwardGrading Z).part M e) :
    ((pointPushforwardCup Z c).app M).hom x ∈
      (totalPointPushforwardGrading Z).part M (e + a) := by
  exact integerSumShift_mem_part (F := pointPushforward Z) (a : ℤ) _ hx

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {a : ℕ}
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) a}

/-- Cup product by classes of degree `a` raises the degree of cohomology on the Satake category
by `a`. -/
theorem classCupMap_mem_part (hc : ρ.CommutesWithCup γ c) (A : ρ.SatakeCategory P) (e : ℤ)
    (x : (ρ.cohomology P γ).obj A) (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    ((ρ.classCupMap P hc).app A).hom x ∈ (ρ.cohomologyGrading P γ).part A (e + a) :=
  raises_of_heq (fun B e z hz => whiskerLeft_descendMap_mem_part (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
      (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι
      (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
      (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx)
      (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (c n)) hc (a : ℤ)
      (fun n _ _ _ hy => pointPushforwardCup_mem_part (c n) hy) B e (z := z) hz)
    (gr := ρ.cohomologyGrading P γ) (η := ρ.classCupMap P hc) rfl HEq.rfl HEq.rfl A e x hx

end Cup

end LanglandsSatake

end
