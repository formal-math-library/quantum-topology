import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Extension of a bundle by one stratum

A bundle over the `(n + 1)`-simplex consists of its restriction to the last face and of the data
that concern its last stratum.

## Main definitions

* `HigherFusion.Region.TopStratum b`: the data of a last stratum over the bundle `b`.
* `HigherFusion.Region.SimplexBundle.extend b d`: the bundle over the `(n + 1)`-simplex.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {n : ℕ}

/-- The data of a bundle over the `(n + 1)`-simplex that concern its last stratum, for the bundle
`b` over the last face. -/
@[ext]
structure TopStratum (b : SimplexBundle P n) where
  /-- The fibre over the last vertex. -/
  fibre : Region P
  /-- The resolution of the last stratum. -/
  U : Set (P.prod (cube (n + 1))).Space
  /-- Its link maps. -/
  link : Fin (n + 1) → (P.prod (cube (n + 1))).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  frame : Fin (n + 1) → (P.prod (cube (n + 1))).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  subset : ∀ x ∈ U, (x.1, x.2.1) ∈ fibre.space ∧ ∀ k, x.2.2 k ∈ Icc 0 1
  generic : ∀ x : (P.prod (cube (n + 1))).Space, (x.1, x.2.1) ∈ fibre.space →
    (∀ k, x.2.2 k ∈ Ioc 0 1) → x ∈ U
  isFramedMap : ∀ i : Fin (n + 1), IsFramedMap (resolved fibre {x | x.2.2 ∈ face i (n + 1)})
    ((resolved (b.fibre i) (b.U i)).pull (Prod.map id (lower i.2.le)))
    (U ∩ {x | x.2.2 ∈ face i (n + 1)}) (link i) (frame i)
  trans : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ U, x.2.2 ∈ face i (n + 1) →
    x.2.2 ∈ face j (n + 1) → b.link i j h (toLower j.2.le x (link j x)) = link i x ∧
      ∀ t, b.frame i j h (toLower j.2.le x (link j x)) t * frame j x t = frame i x t

namespace TopStratum

variable {b : SimplexBundle P n} (d : TopStratum b)

/-- The resolution of the last stratum is open. -/
theorem exists_isOpen : ∃ O, IsOpen O ∧
    d.U = O ∩ (resolved d.fibre {x | x.2.2 ∈ face (n + 1) (n + 1)}).space := by
  choose O hO hU using fun i => (d.isFramedMap i).exists_isOpen
  refine ⟨⋂ i : Fin (n + 1), O i ∪ {x | x.2.2 i ≠ 0}, isOpen_iInter_of_finite fun i => (hO i).union
    (isOpen_ne_fun ((continuous_apply i).comp' (continuous_snd.comp' continuous_snd))
      continuous_const), Set.ext fun x => ⟨fun hx => ?_, fun ⟨hx, hx'⟩ => ?_⟩⟩
  · obtain ⟨hD, hu⟩ := d.subset x hx
    refine ⟨mem_iInter.2 fun i => ?_, hD, hu, fun h => absurd h (lt_irrefl _)⟩
    by_cases h : x.2.2 i = 0
    · exact .inl ((hU i).le ⟨hx, hu, fun _ => h⟩).1
    · exact .inr h
  · obtain ⟨hD, hu, -⟩ := hx'
    by_cases! h : ∃ i, x.2.2 i = 0
    · obtain ⟨i, hi⟩ := h
      exact ((hU i).ge ⟨(mem_iInter.1 hx i).resolve_right fun h => h hi, hD, hu, fun _ => hi⟩).1
    · exact d.generic x hD fun k => ⟨(hu k).1.lt_of_ne' (h k), (hu k).2⟩

/-- The identity of the resolution of the last stratum. -/
theorem isFramedMap_last : IsFramedMap (resolved d.fibre {x | x.2.2 ∈ face (n + 1) (n + 1)})
    ((resolved d.fibre d.U).pull (Prod.map id (lower le_rfl)))
    (d.U ∩ {x | x.2.2 ∈ face (n + 1) (n + 1)}) (d.U.indicator Prod.fst)
      (d.U.indicator fun _ _ => 1) := by
  obtain ⟨O, hO, hU⟩ := d.exists_isOpen
  let R := resolved d.fibre {x | x.2.2 ∈ face (n + 1) (n + 1)}
  have e : R.inter O = resolved d.fibre d.U :=
    Region.ext (hU ▸ Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2, hx.1⟩, fun hx => hx.2.symm⟩) rfl rfl
  have hI : d.U ∩ {x | x.2.2 ∈ face (n + 1) (n + 1)} = d.U :=
    inter_eq_left.2 fun x hx => ⟨(d.subset x hx).2, fun h => absurd h (lt_irrefl _)⟩
  have h := isFramedMap_id_inter R hO
  rw [e, inter_comm, ← hU] at h
  rw [hI]
  exact h

/-- The last stratum over the parameters `Q` given by one over `P`. -/
def pull (g : Q.Point → P.Point) (hg : IsSmooth g) : TopStratum (b.pull g hg) where
  fibre := d.fibre.pull g
  U := {x | (x.1, g x.2.1, x.2.2) ∈ d.U}
  link i x := d.link i (x.1, g x.2.1, x.2.2)
  frame i x := d.frame i (x.1, g x.2.1, x.2.2)
  subset _ hx := d.subset _ hx
  generic _ hx hu := d.generic _ hx hu
  isFramedMap i := Map.isFramedMap_pull (P := Q.prod (cube (n + 1))) (Q := P.prod (cube (n + 1)))
    ⟨_, _, _, d.isFramedMap i⟩ (g := Prod.map g id)
      ((hg.comp (isSmooth_fst (Q := cube (n + 1)))).prodMk contDiff_snd)
  trans i j h _ hx := d.trans i j h _ hx

end TopStratum

namespace SimplexBundle

/-- The bundle over the `(n + 1)`-simplex with a given last stratum. -/
def extend (b : SimplexBundle P n) (d : TopStratum b) : SimplexBundle P (n + 1) where
  fibre j := if h : (j : ℕ) < n + 1 then b.fibre ⟨j, h⟩ else d.fibre
  U j := if h : (j : ℕ) < n + 1 then b.U ⟨j, h⟩ else {x | toLower (not_lt.1 h) x x.1 ∈ d.U}
  link i j h := if hj : (j : ℕ) < n + 1 then b.link ⟨i, (Fin.le_def.1 h).trans_lt hj⟩ ⟨j, hj⟩ h else
    if hi : (i : ℕ) < n + 1 then fun x => d.link ⟨i, hi⟩ (toLower (not_lt.1 hj) x x.1) else
      fun x => d.U.indicator Prod.fst (toLower (not_lt.1 hj) x x.1)
  frame i j h :=
    if hj : (j : ℕ) < n + 1 then b.frame ⟨i, (Fin.le_def.1 h).trans_lt hj⟩ ⟨j, hj⟩ h else
      if hi : (i : ℕ) < n + 1 then fun x => d.frame ⟨i, hi⟩ (toLower (not_lt.1 hj) x x.1) else
        fun x => d.U.indicator (fun _ _ => 1) (toLower (not_lt.1 hj) x x.1)
  subset := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [Fin.val_last, lt_irrefl, dite_false]
      exact d.subset
    · simp only [Fin.val_castSucc, j.2, dite_true]
      exact b.subset j
  generic := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [Fin.val_last, lt_irrefl, dite_false]
      exact d.generic
    · simp only [Fin.val_castSucc, j.2, dite_true]
      exact b.generic j
  isFramedMap i j h := by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, lt_irrefl, dite_false]
        exact d.isFramedMap_last
      | cast i =>
        simp only [Fin.val_last, Fin.val_castSucc, i.2, lt_irrefl, dite_false, dite_true]
        exact d.isFramedMap i
    | cast j =>
      have hi : (i : ℕ) < n + 1 := (Fin.le_def.1 h).trans_lt j.2
      simp only [Fin.val_castSucc, j.2, hi, dite_true]
      exact b.isFramedMap ⟨i, hi⟩ j h
  refl := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [Fin.val_last, lt_irrefl, dite_false]
      exact fun x hx => ⟨indicator_of_mem hx _, fun t => congrFun (indicator_of_mem hx _) t⟩
    · simp only [Fin.val_castSucc, j.2, dite_true]
      exact b.refl j
  trans i j k h h' := by
    induction k using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, lt_irrefl, dite_false]
        intro x hx _ _
        have e₁ : toLower h' x (d.U.indicator Prod.fst (toLower le_rfl x x.1)) = x :=
          Prod.ext (indicator_of_mem hx _) rfl
        have e₂ : d.U.indicator (fun _ (_ : unitInterval) => (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (toLower le_rfl x x.1) = fun _ => 1 := indicator_of_mem hx _
        rw [e₁, e₂]
        exact ⟨rfl, fun t => mul_one _⟩
      | cast j =>
        have hi : (i : ℕ) < n + 1 := (Fin.le_def.1 h).trans_lt j.2
        simp only [Fin.val_last, Fin.val_castSucc, j.2, hi, lt_irrefl, dite_false, dite_true]
        exact d.trans ⟨i, hi⟩ j h
    | cast k =>
      have hj : (j : ℕ) < n + 1 := (Fin.le_def.1 h').trans_lt k.2
      have hi : (i : ℕ) < n + 1 := (Fin.le_def.1 h).trans_lt hj
      simp only [Fin.val_castSucc, k.2, hj, hi, dite_true]
      exact b.trans ⟨i, hi⟩ ⟨j, hj⟩ k h h'

/-- Extension commutes with pulling back along maps of the parameters. -/
theorem pull_extend {b : SimplexBundle P n} (d : TopStratum b) (g : Q.Point → P.Point)
    (hg : IsSmooth g) : (b.extend d).pull g hg = (b.pull g hg).extend (d.pull g hg) := by
  refine SimplexBundle.ext (funext fun j => ?_) (funext fun j => ?_)
    (funext fun i => funext fun j => funext fun h => ?_)
    (funext fun i => funext fun j => funext fun h => ?_) <;>
  · dsimp only [pull, extend]
    split_ifs <;> rfl

/-- The bundle over the last face. -/
def init (b : SimplexBundle P (n + 1)) : SimplexBundle P n where
  fibre j := b.fibre j.castSucc
  U j := b.U j.castSucc
  link i j := b.link i.castSucc j.castSucc
  frame i j := b.frame i.castSucc j.castSucc
  subset j := b.subset j.castSucc
  generic j := b.generic j.castSucc
  isFramedMap i j := b.isFramedMap i.castSucc j.castSucc
  refl j := b.refl j.castSucc
  trans i j k := b.trans i.castSucc j.castSucc k.castSucc

/-- The data of a bundle that concern its last stratum. -/
def top (b : SimplexBundle P (n + 1)) : TopStratum b.init where
  fibre := b.fibre (Fin.last _)
  U := b.U (Fin.last _)
  link i := b.link i.castSucc (Fin.last _) (Fin.le_last _)
  frame i := b.frame i.castSucc (Fin.last _) (Fin.le_last _)
  subset := b.subset (Fin.last _)
  generic := b.generic (Fin.last _)
  isFramedMap i := b.isFramedMap i.castSucc (Fin.last _) (Fin.le_last _)
  trans i j h := b.trans i.castSucc j.castSucc (Fin.last _) h (Fin.le_last _)

/-- A bundle consists of its last face and its last stratum. -/
theorem extend_init_top (b : SimplexBundle P (n + 1)) : b.init.extend b.top = b := by
  have hU : (b.init.extend b.top).U = b.U := funext <| Fin.lastCases (dif_neg (lt_irrefl _))
    fun j => dif_pos j.2
  refine ext_of_mem (funext <| Fin.lastCases (dif_neg (lt_irrefl _)) fun j => dif_pos j.2) hU
    fun i j h x hx hi => ?_
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      have h₁ := (b.init.extend b.top).refl _ x hx
      have h₂ := b.refl _ x (hU ▸ hx)
      exact ⟨h₁.1.trans h₂.1.symm, funext fun t => (h₁.2 t).trans (h₂.2 t).symm⟩
    | cast i =>
      simp only [extend, Fin.val_last, Fin.val_castSucc, i.2, lt_irrefl, dite_false, dite_true]
      exact ⟨rfl, rfl⟩
  | cast j =>
    simp only [extend, Fin.val_castSucc, j.2, dite_true]
    exact ⟨rfl, rfl⟩

end SimplexBundle

end HigherFusion.Region

end
