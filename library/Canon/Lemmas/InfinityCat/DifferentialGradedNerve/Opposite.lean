import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.Algebra.BigOperators.Fin

/-!
# The differential graded nerve of the opposite category

The opposite of a differential graded category has the same complexes of morphisms with source and
target exchanged, and `g ∘ f` is `(-1)^(pq) f ∘ g` for `g` of degree `p` and `f` of degree `q`.
Reading a simplex backwards and multiplying its values on chains with `m` interior entries by
`(-1)^(m choose 2)` identifies the opposite of the nerve with the nerve of the opposite.

## Main definitions and results

* `CategoryTheory.EnrichedDGCategory.oppositeDG`: the opposite differential graded category.
* `InfinityCat.DGNerve.Reversal`: functors exchanging the order of composition.
* `InfinityCat.DGNerve.dgNerveOpIso`: the identification of the nerves.
-/

universe w v u u'

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CategoryTheory.EnrichedDGCategory

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The opposite differential graded category. -/
instance oppositeDG : EnrichedDGCategory.{v} k Cᵒᵖ where
  hom X Y := hom (k := k) Y.unop X.unop
  comp p q n h := (p * q).negOnePow • (comp (k := k) q p n (by omega)).flip
  id X := id (k := k) X.unop
  leibniz {X Y Z} p q n p' q' n' h hp hq hn g f := by
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, map_zsmul, Units.smul_def]
    rw [leibniz (k := k) q p n q' p' n' (by omega) hq hp hn f g, smul_add, add_comm]
    simp only [Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    obtain rfl : p' = p - 1 := by omega
    obtain rfl : q' = q - 1 := by omega
    have e₁ : ((p - 1) * q).negOnePow = (p * q + q).negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 ⟨-q, by ring⟩
    have e₂ : (p + p * (q - 1)).negOnePow = (p * q).negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 ⟨0, by ring⟩
    rw [e₁, e₂]
  id_comp q f := by
    simp only [LinearMap.flip_apply, zero_mul, Int.negOnePow_zero, one_smul]
    exact comp_id q f
  comp_id p g := by
    simp only [LinearMap.flip_apply, mul_zero, Int.negOnePow_zero, one_smul]
    exact id_comp p g
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f := by
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, map_zsmul, Units.smul_def, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    rw [assoc (k := k) r q p qr pq n (by omega) (by omega) (by omega) (by omega) f g h]
    subst h₁ h₃
    refine congrArg (fun s : ℤˣ => (s : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ⟨0, by ring⟩)

end CategoryTheory.EnrichedDGCategory

namespace InfinityCat.DGNerve

open EnrichedDGCategory

/-- A map of differential graded categories that exchanges the order of composition. -/
structure Reversal (k : Type w) [CommRing k] (C : Type u) (D : Type u')
    [EnrichedDGCategory.{v} k C] [EnrichedDGCategory.{v} k D] where
  /-- The map on objects. -/
  obj : C → D
  /-- The map on morphisms. -/
  map (X Y : C) : hom (k := k) X Y ⟶ hom (k := k) (obj Y) (obj X)
  map_id (X : C) : ((map X X).f 0).hom (id (k := k) X) = id (k := k) (obj X)
  map_comp {X Y Z : C} (p q n : ℤ) (h : p + q = n) (g : (hom (k := k) Y Z).X p)
    (f : (hom (k := k) X Y).X q) :
    ((map X Z).f n).hom (comp (k := k) p q n h g f) =
      (p * q).negOnePow • comp (k := k) q p n (by omega) (((map X Y).f q).hom f)
        (((map Y Z).f p).hom g)

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  {D : Type u'} [EnrichedDGCategory.{v} k D] {n : ℕ}

/-- A tuple read backwards. -/
def revTuple {m : ℕ} (c : Fin m → Fin (n + 1)) : Fin m → Fin (n + 1) :=
  fun s => (c s.rev).rev

/-- A tuple read backwards twice is the tuple. -/
theorem revTuple_revTuple {m : ℕ} (c : Fin m → Fin (n + 1)) : revTuple (revTuple c) = c :=
  funext fun s => by simp [revTuple]

/-- A weakly increasing tuple read backwards is weakly increasing. -/
theorem IsChain.rev {m : ℕ} {i j : Fin (n + 1)} {c : Fin m → Fin (n + 1)} (h : IsChain i j c) :
    IsChain j.rev i.rev (revTuple c) :=
  ⟨Fin.rev_le_rev.2 h.le, fun _ _ hab => Fin.rev_le_rev.2 (h.mono (Fin.rev_le_rev.2 hab)),
    fun _ => Fin.rev_le_rev.2 (h.le_right _), fun _ => Fin.rev_le_rev.2 (h.left_le _)⟩

/-- A strictly increasing tuple read backwards is strictly increasing. -/
theorem IsStrictChain.rev {m : ℕ} {i j : Fin (n + 1)} {c : Fin m → Fin (n + 1)}
    (h : IsStrictChain i j c) : IsStrictChain j.rev i.rev (revTuple c) :=
  ⟨Fin.rev_lt_rev.2 h.lt, fun _ _ hab => Fin.rev_lt_rev.2 (h.strictMono (Fin.rev_lt_rev.2 hab)),
    fun _ => Fin.rev_lt_rev.2 (h.lt_right _), fun _ => Fin.rev_lt_rev.2 (h.left_lt _)⟩

/-- The sign of a chain with `m` interior entries read backwards. -/
def revSign (m : ℕ) : ℤˣ :=
  ((m.choose 2 : ℕ) : ℤ).negOnePow

/-- The sign squares to one. -/
theorem revSign_mul_self (m : ℕ) : revSign m * revSign m = 1 :=
  Int.units_mul_self _

/-- The sign of the next length. -/
theorem revSign_succ (m : ℕ) : revSign (m + 1) = (m : ℤ).negOnePow * revSign m := by
  rw [revSign, revSign, ← Int.negOnePow_add]
  congr 1
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

/-- The sign of a concatenation. -/
theorem revSign_add (a b : ℕ) :
    revSign (a + b) = revSign a * revSign b * ((a : ℤ) * b).negOnePow := by
  induction b with
  | zero => simp [revSign]
  | succ b ih =>
    rw [← Nat.add_assoc, revSign_succ, ih, revSign_succ]
    have e : ((a : ℤ) * ((b + 1 : ℕ) : ℤ)).negOnePow =
        ((a : ℤ) * b).negOnePow * (a : ℤ).negOnePow := by
      rw [← Int.negOnePow_add]
      congr 1
    rw [e, Nat.cast_add, Int.negOnePow_add]
    ac_rfl

namespace Reversal

variable (F : Reversal.{w, v} k C D)

/-- Images of values on corresponding tuples correspond. -/
theorem map_f_heq (x : Simplex k C n) {m m' : ℕ} (hm : m = m') {i i' j j' : Fin (n + 1)}
    (hi : i = i') (hj : j = j') {c : Fin m → Fin (n + 1)} {c' : Fin m' → Fin (n + 1)}
    (hc : ∀ t, c t = c' (Fin.cast hm t)) (h : IsChain i j c) (h' : IsChain i' j' c') :
    HEq (((F.map (x.obj i) (x.obj j)).f (m : ℤ)).hom (x.f m i j c h))
      (((F.map (x.obj i') (x.obj j')).f (m' : ℤ)).hom (x.f m' i' j' c' h')) := by
  subst hm hi hj
  obtain rfl : c = c' := funext hc
  rfl

/-- The map on morphisms commutes with the differentials. -/
theorem map_d {X Y : C} (p q : ℤ) (f : (hom (k := k) X Y).X p) :
    ((hom (k := k) (F.obj Y) (F.obj X)).d p q).hom (((F.map X Y).f p).hom f) =
      ((F.map X Y).f q).hom (((hom (k := k) X Y).d p q).hom f) :=
  ConcreteCategory.congr_hom ((F.map X Y).comm p q) f

/-- The values of the simplex read backwards. -/
def revValue (x : Simplex k C n) (m : ℕ) (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1))
    (h : IsChain i j c) :
    (hom (k := k) (F.obj (x.obj i.rev)) (F.obj (x.obj j.rev))).X (m : ℤ) :=
  revSign m • ((F.map (x.obj j.rev) (x.obj i.rev)).f (m : ℤ)).hom
    (x.f m j.rev i.rev (revTuple c) h.rev)

/-- The simplex read backwards. -/
abbrev simplex (x : Simplex k C n) : Simplex k D n where
  obj i := F.obj (x.obj i.rev)
  f := F.revValue x
  f_self i c h := by
    rw [revValue, x.f_self, show revSign 0 = 1 from Int.negOnePow_zero, one_smul]
    exact F.map_id _
  f_eq_zero m i j c h hn := by
    rw [revValue, x.f_eq_zero m _ _ _ h.rev fun hs => hn (by
      simpa [revTuple_revTuple] using hs.rev), map_zero, smul_zero]
  d_f_zero i j c h _ := by
    rw [revValue, show revSign 0 = 1 from Int.negOnePow_zero, one_smul]
    refine (F.map_d _ _ _).trans ?_
    exact (congrArg _ (x.d_f_zero' _ _ _ h.rev)).trans (map_zero _)
  d_f_succ m i j c h _ := by
    simp only [revValue, Units.smul_def, map_zsmul]
    rw [F.map_d, x.d_f_succ' m _ _ _ h.rev, map_sum, Finset.smul_sum,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hm : (t : ℕ) ≤ m := Nat.le_of_lt_succ t.isLt
    have hr : (Fin.revPerm t : ℕ) = m - t := by simp [Fin.val_rev]
    have hmid : revTuple c (Fin.revPerm t) = (c t).rev := by simp [revTuple]
    simp only [map_zsmul, Units.smul_def, map_sub, smul_smul, smul_sub, F.map_comp,
      LinearMap.smul_apply]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (congrArg (fun v => (_ : ℤ) • v) (eq_of_heq (F.map_f_heq x rfl rfl rfl (fun s => ?_)
        (h.rev.delete (Fin.revPerm t)) (h.delete t).rev))).trans ?_
      · simp [revTuple, Fin.succAbove_rev_left]
      · refine congrArg (fun s : ℤ => s • _) ?_
        simp only [← Units.val_mul, hr]
        refine congrArg Units.val ?_
        rw [revSign_succ, mul_right_comm, ← Int.negOnePow_add]
        refine congrArg (· * revSign m) ((Int.negOnePow_eq_iff _ _).2 ?_)
        exact ⟨(t : ℕ), by omega⟩
    · refine (congrArg (fun v => (_ : ℤ) • v) (eq_of_heq (comp_heq rfl
        (congrArg (fun v => F.obj (x.obj v)) hmid) rfl
        (congrArg Nat.cast hr) (congrArg Nat.cast (show m - (Fin.revPerm t : ℕ) = t by omega))
        _ (show ((m - (t : ℕ) : ℕ) : ℤ) + ((t : ℕ) : ℤ) = m by omega)
        (F.map_f_heq x hr rfl hmid (fun s => ?_) _ (h.upper t).rev)
        (F.map_f_heq x (show m - (Fin.revPerm t : ℕ) = t by omega) hmid rfl (fun s => ?_)
          _ (h.lower t).rev)))).trans ?_
      · simp only [upperPart, lowerPart, revTuple]
        refine congrArg Fin.rev (congrArg c (Fin.ext ?_))
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      · simp only [upperPart, lowerPart, revTuple]
        refine congrArg Fin.rev (congrArg c (Fin.ext ?_))
        simp only [Fin.val_rev, Fin.val_cast, Fin.revPerm_apply]
        omega
      · refine congrArg (fun s : ℤ => s • _) ?_
        simp only [← Units.val_mul, hr, show m - (m - (t : ℕ)) = t by omega]
        refine congrArg Units.val ?_
        have hs : revSign (m + 1) = (m : ℤ).negOnePow *
            (revSign (m - t) * revSign t * (((m - t : ℕ) : ℤ) * (t : ℕ)).negOnePow) := by
          rw [← revSign_add, show m - (t : ℕ) + t = m by omega, ← revSign_succ]
        have e : ((m + 1 - (m - t) : ℕ) : ℤ).negOnePow * (m : ℤ).negOnePow =
            ((m + 1 - t : ℕ) : ℤ).negOnePow := by
          rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
          exact ⟨(t : ℕ), by omega⟩
        have e' : (((t : ℕ) : ℤ) * ((m - t : ℕ) : ℤ)).negOnePow *
            (((m - t : ℕ) : ℤ) * ((t : ℕ) : ℤ)).negOnePow = 1 := by
          rw [mul_comm ((t : ℕ) : ℤ)]
          exact Int.units_mul_self _
        rw [hs]
        calc _ = (((m + 1 - (m - t) : ℕ) : ℤ).negOnePow * (m : ℤ).negOnePow) *
              ((((t : ℕ) : ℤ) * ((m - t : ℕ) : ℤ)).negOnePow *
                (((m - t : ℕ) : ℤ) * ((t : ℕ) : ℤ)).negOnePow) *
              (revSign (m - t) * revSign t) := by ac_rfl
          _ = _ := by rw [e, e', mul_one]; ac_rfl

/-- Multiples of corresponding morphisms correspond. -/
theorem smul_heq {U U' V V' : D} (hU : U = U') (hV : V = V') {q : ℤ} (s : ℤˣ)
    {a : (hom (k := k) U V).X q} {b : (hom (k := k) U' V').X q} (e : HEq a b) :
    HEq (s • a) (s • b) := by
  subst hU hV
  rw [eq_of_heq e]

/-- The values of the simplex read backwards, on all tuples. -/
theorem rawValue_simplex (x : Simplex k C n) {m : ℕ} {i j : Fin (n + 1)}
    {c : Fin m → Fin (n + 1)} (h : IsChain i j c) :
    (F.simplex x).rawValue m i j c = revSign m •
      ((F.map (x.obj j.rev) (x.obj i.rev)).f (m : ℤ)).hom
        (x.rawValue m j.rev i.rev (revTuple c)) :=
  ((F.simplex x).rawValue_eq h).trans
    (congrArg (fun v => revSign m • ((F.map _ _).f (m : ℤ)).hom v) (x.rawValue_eq h.rev).symm)

/-- Reading backwards commutes with restriction. -/
theorem simplex_map {l : ℕ} (x : Simplex k C n) (α : Fin (l + 1) →o Fin (n + 1))
    (α' : Fin (l + 1) →o Fin (n + 1)) (hα : ∀ i, α' i = (α i.rev).rev) :
    F.simplex (x.map α) = (F.simplex x).map α' := by
  have hr : ∀ i, (α' i).rev = α i.rev := fun i => by rw [hα, Fin.rev_rev]
  refine Simplex.ext_rawValue
    (funext fun i => congrArg (fun v => F.obj (x.obj v)) (hr i).symm) fun m i j c h => ?_
  rw [Simplex.rawValue_eq _ h, Simplex.rawValue_eq _ h]
  refine smul_heq (congrArg (fun v => F.obj (x.obj v)) (hr i).symm)
    (congrArg (fun v => F.obj (x.obj v)) (hr j).symm) _
    (F.map_f_heq x rfl (hr j).symm (hr i).symm (fun t => ?_) _ _)
  simp [revTuple, hα]

/-- Reading backwards twice along inverse reversals gives the simplex back. -/
theorem simplex_simplex (G : Reversal.{w, v} k D C) (hGF : ∀ X, G.obj (F.obj X) = X)
    (hmap : ∀ (X Y : C) (p : ℤ) (f : (hom (k := k) X Y).X p),
      HEq (((G.map _ _).f p).hom (((F.map X Y).f p).hom f)) f)
    (x : Simplex k C n) : G.simplex (F.simplex x) = x := by
  refine Simplex.ext_rawValue (funext fun i => (hGF _).trans (by rw [Fin.rev_rev]))
    fun m i j c h => ?_
  rw [rawValue_simplex _ _ h, rawValue_simplex _ _ h.rev]
  simp only [Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, revSign_mul_self,
    Units.val_one, one_smul]
  refine (hmap _ _ _ _).trans (Simplex.rawValue_heq rfl rfl (Fin.rev_rev i) (Fin.rev_rev j)
    fun t => ?_)
  simp [revTuple]

end Reversal

variable (k C)

/-- The passage to the opposite category. -/
def toOpposite : Reversal.{w, v} k C Cᵒᵖ where
  obj := op
  map X Y := 𝟙 (hom (k := k) X Y)
  map_id _ := rfl
  map_comp p q n h g f := by
    show _ = (p * q).negOnePow • ((q * p).negOnePow • comp (k := k) p q n h g f)
    rw [smul_smul, mul_comm q p, Int.units_mul_self, one_smul]
    rfl

/-- The passage back from the opposite category. -/
def ofOpposite : Reversal.{w, v} k Cᵒᵖ C where
  obj := unop
  map X Y := 𝟙 (hom (k := k) Y.unop X.unop)
  map_id _ := rfl
  map_comp _ _ _ _ _ _ := rfl

/-- **The opposite of the nerve is the nerve of the opposite.** -/
def dgNerveOpIso : (dgNerve k C).op ≅ dgNerve k Cᵒᵖ :=
  NatIso.ofComponents (fun Δ => Equiv.toIso
    { toFun := fun x => (toOpposite k C).simplex (SSet.opObjEquiv x)
      invFun := fun y => SSet.opObjEquiv.symm ((ofOpposite k C).simplex y)
      left_inv := fun x => (toOpposite k C).simplex_simplex (ofOpposite k C) (fun _ => rfl)
        (fun _ _ _ _ => HEq.rfl) x
      right_inv := fun y => (ofOpposite k C).simplex_simplex (toOpposite k C) (fun _ => rfl)
        (fun _ _ _ _ => HEq.rfl) y })
    fun {Δ Δ'} θ => by
      ext x
      exact (toOpposite k C).simplex_map _ _ _ fun i => by simp [SimplexCategory.rev_map_apply]

end InfinityCat.DGNerve
