import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Classes of loops in the homotopy group `π₀` of an orthogonal spectrum

An element of the colimit `π₀X = colim π_n(X_n)` is the class of a loop `Iⁿ → X_n`, and two loops
have the same class when they become homotopic after some stabilisations.
-/

open CategoryTheory Limits OnePoint

noncomputable section

namespace FurtherTheory

variable {X : OrthogonalSpectrum.{0}}

/-- The stabilisation of a loop `Iᵈ → X_e`: the loop `(t, s) ↦ σ(p(t), c(s))` in `X_{e+1}`, with
`c` the coordinate of the circle. -/
def stabLoop {d e : ℕ} (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    GenLoop (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1)) :=
  SymmetricSpectrum.stabilizationLoop X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
    (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
    (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) p

/-- Stabilisation on homotopy classes. -/
def stabMap {d e : ℕ} (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    HomotopyGroup (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1)) :=
  SymmetricSpectrum.stabilization X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
    (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
    (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) d e x

/-- Colimit inclusions agree at equal indices on heterogeneously equal elements. -/
theorem colimit_ι_heq (F : ℕ ⥤ AddCommGrpCat.{0}) {n m : ℕ} (h : n = m) (a : F.obj n)
    (b : F.obj m) (hab : HEq a b) : colimit.ι F n a = colimit.ι F m b := by
  subst h
  rw [eq_of_heq hab]

/-- The class of an element at the standard level is the inclusion into the colimit. -/
theorem naiveClass_eq (X : OrthogonalSpectrum.{0}) (k : ℤ) (j : ℕ)
    (hd : ((k.toNat + j + 2 : ℕ) : ℤ) = k + ((-k).toNat + j + 2 : ℕ))
    (he : (-k).toNat + 2 ≤ (-k).toNat + j + 2)
    (x : HomotopyGroup (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _)) :
    X.naiveClass k hd he x = colimit.ι (X.naiveLevels k) j (Additive.ofMul x) := by
  unfold OrthogonalSpectrum.naiveClass
  exact colimit_ι_heq _ (by omega) _ _ (cast_heq _ x)

/-- The maps of the sequence `π_n(X_n)` are the stabilisations. -/
theorem naiveLevels_map_succ (X : OrthogonalSpectrum.{0}) (k : ℤ) (j : ℕ)
    (x : (X.naiveLevels k).obj j) :
    (X.naiveLevels k).map (homOfLE (Nat.le_succ j)) x =
      Additive.ofMul
        (stabMap (X := X) (d := k.toNat + j + 2) (e := (-k).toNat + j + 2) x.toMul) := by
  unfold OrthogonalSpectrum.naiveLevels SymmetricSpectrum.naiveLevelsOf
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- A loop and its stabilisation have the same class. -/
theorem naiveClass_stabMap (X : OrthogonalSpectrum.{0}) (k : ℤ) {d e : ℕ}
    (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e) (hd' : ((d + 1 : ℕ) : ℤ) = k + (e + 1 : ℕ))
    (he' : (-k).toNat + 2 ≤ e + 1) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    X.naiveClass k hd' he' (stabMap x) = X.naiveClass k hd he x := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  refine (naiveClass_eq X k (j + 1) hd' he' _).trans ?_
  refine Eq.trans ?_ (naiveClass_eq X k j hd he x).symm
  rw [← colimit.w (X.naiveLevels k) (homOfLE (Nat.le_succ j))]
  exact congrArg (colimit.ι (X.naiveLevels k) (j + 1))
    (naiveLevels_map_succ X k j (Additive.ofMul x)).symm

/-- The class in `π₀X` of a loop `Iⁿ → X_n`, for `n ≥ 2`. -/
def loopClass {n : ℕ} (hn : 2 ≤ n) (p : GenLoop (Fin n) (X.X n) (X.base n)) :
    X.naiveHomotopyGroup 0 :=
  X.naiveClass 0 (d := n) (e := n) (zero_add _).symm (by simpa using hn) ⟦p⟧

theorem loopClass_stabLoop {n : ℕ} (hn : 2 ≤ n) (p : GenLoop (Fin n) (X.X n) (X.base n)) :
    loopClass (hn.trans n.le_succ) (stabLoop p) = loopClass hn p :=
  naiveClass_stabMap X 0 _ _ _ _ ⟦p⟧

/-- The iterated stabilisation of a loop `Iⁿ → X_n`. -/
def stabLoops {n : ℕ} (p : GenLoop (Fin n) (X.X n) (X.base n)) :
    ∀ m : ℕ, GenLoop (Fin (n + m)) (X.X (n + m)) (X.base (n + m))
  | 0 => p
  | m + 1 => stabLoop (stabLoops p m)

theorem loopClass_stabLoops {n : ℕ} (hn : 2 ≤ n) (p : GenLoop (Fin n) (X.X n) (X.base n))
    (m : ℕ) : loopClass (hn.trans (n.le_add_right m)) (stabLoops p m) = loopClass hn p := by
  induction m with
  | zero => rfl
  | succ m ih => exact (loopClass_stabLoop _ _).trans ih

theorem loopClass_eq_of_homotopic {n : ℕ} (hn : 2 ≤ n)
    {p q : GenLoop (Fin n) (X.X n) (X.base n)} (h : GenLoop.Homotopic p q) :
    loopClass hn p = loopClass hn q :=
  congrArg (X.naiveClass 0 _ _) (Quotient.sound h)

/-- Every element of `π₀X` is the class of a loop `Iⁿ → X_n` with `n ≥ 2`. -/
theorem exists_loopClass (x : X.naiveHomotopyGroup 0) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (p : GenLoop (Fin n) (X.X n) (X.base n)), loopClass hn p = x := by
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels 0) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul y)
  refine ⟨0 + j + 2, by omega, p, ?_⟩
  refine (naiveClass_eq X 0 j _ _ ⟦p⟧).trans ?_
  exact congrArg (fun z => colimit.ι (X.naiveLevels 0) j (Additive.ofMul z)) hp

theorem naiveLevels_map (X : OrthogonalSpectrum.{0}) {i : ℕ}
    (p : GenLoop (Fin (0 + i + 2)) (X.X (0 + i + 2)) (X.base (0 + i + 2))) (m : ℕ)
    (f : i ⟶ i + m) :
    (X.naiveLevels 0).map f (Additive.ofMul ⟦p⟧ : (X.naiveLevels 0).obj i) =
      (cast (by rw [show 0 + i + 2 + m = 0 + (i + m) + 2 by omega]; rfl) (⟦stabLoops p m⟧ :
        HomotopyGroup (Fin (0 + i + 2 + m)) (X.X (0 + i + 2 + m)) (X.base (0 + i + 2 + m))) :
        (X.naiveLevels 0).obj (i + m)) := by
  induction m with
  | zero =>
    obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    rfl
  | succ m ih =>
    obtain rfl : f = homOfLE (Nat.le_add_right i m) ≫ homOfLE (Nat.le_succ (i + m)) :=
      Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_comp]
    refine (congrArg ((X.naiveLevels 0).map (homOfLE (Nat.le_succ (i + m))))
      (ih (homOfLE (Nat.le_add_right i m)))).trans ?_
    refine (naiveLevels_map_succ X 0 (i + m) _).trans (eq_of_heq ?_)
    have key : ∀ {a b : ℕ} (_ : a = b) (x : HomotopyGroup (Fin a) (X.X a) (X.base a))
        (y : HomotopyGroup (Fin b) (X.X b) (X.base b)), HEq x y → HEq (stabMap x) (stabMap y) := by
      rintro _ _ rfl x y h
      rw [eq_of_heq h]
    exact (key (by omega) _ (⟦stabLoops p m⟧ : HomotopyGroup _ _ _) (cast_heq _ _)).trans
      (cast_heq _ _).symm

/-- Two loops `Iⁿ → X_n` have the same class exactly when some iterated stabilisations of them
are homotopic. -/
theorem loopClass_eq_iff {n : ℕ} (hn : 2 ≤ n) {p q : GenLoop (Fin n) (X.X n) (X.base n)} :
    loopClass hn p = loopClass hn q ↔ ∃ m, GenLoop.Homotopic (stabLoops p m) (stabLoops q m) := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, n = 0 + i + 2 := ⟨n - 2, by omega⟩
    have h' : colimit.ι (X.naiveLevels 0) i (Additive.ofMul ⟦p⟧) =
        colimit.ι (X.naiveLevels 0) i (Additive.ofMul ⟦q⟧) :=
      ((naiveClass_eq X 0 i _ _ ⟦p⟧).symm.trans h).trans (naiveClass_eq X 0 i _ _ ⟦q⟧)
    obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    obtain rfl : f = g := Subsingleton.elim _ _
    rw [naiveLevels_map, naiveLevels_map] at hfg
    exact ⟨m, Quotient.exact ((cast_inj _).1 hfg)⟩
  · rw [← loopClass_stabLoops hn p m, ← loopClass_stabLoops hn q m]
    exact loopClass_eq_of_homotopic _ h

/-- Two elements of `π₀X` are the classes of loops at one level. -/
theorem exists_loopClass_pair (x y : X.naiveHomotopyGroup 0) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (p q : GenLoop (Fin n) (X.X n) (X.base n)),
      loopClass hn p = x ∧ loopClass hn q = y := by
  obtain ⟨n, hn, p, rfl⟩ := exists_loopClass x
  obtain ⟨m, hm, q, rfl⟩ := exists_loopClass y
  have key : ∀ {a b : ℕ} (h : a = b) (ha : 2 ≤ a) (r : GenLoop (Fin a) (X.X a) (X.base a)),
      ∃ r' : GenLoop (Fin b) (X.X b) (X.base b), loopClass (h ▸ ha) r' = loopClass ha r := by
    rintro _ _ rfl ha r
    exact ⟨r, rfl⟩
  obtain ⟨q', hq'⟩ := key (Nat.add_comm m n) (hm.trans (m.le_add_right n)) (stabLoops q n)
  exact ⟨n + m, hn.trans (n.le_add_right m), stabLoops p m, q', loopClass_stabLoops hn p m,
    hq'.trans (loopClass_stabLoops hm q n)⟩

section Map

variable {Y : OrthogonalSpectrum.{0}} (φ : MatrixGroupSpectrum.Hom X Y)

/-- The image of a loop under a map of orthogonal spectra. -/
def mapLoop {d n : ℕ} (p : GenLoop (Fin d) (X.X n) (X.base n)) :
    GenLoop (Fin d) (Y.X n) (Y.base n) :=
  ⟨⟨fun t => φ.f n (p t), (φ.continuous_f n).comp p.1.continuous⟩,
    fun t ht => (congrArg (φ.f n) (p.2 t ht)).trans (φ.f_base n)⟩

theorem mapLoop_stabLoops {n : ℕ} (p : GenLoop (Fin n) (X.X n) (X.base n)) (m : ℕ) :
    mapLoop φ (stabLoops p m) = stabLoops (mapLoop φ p) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans (GenLoop.ext _ _ fun t => ?_) (congrArg stabLoop ih)
    exact φ.f_σ (n + m) 1 (n + m + 1) rfl _ _

end Map

end FurtherTheory
