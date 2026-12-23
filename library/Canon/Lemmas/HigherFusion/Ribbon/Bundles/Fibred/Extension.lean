import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Basic

/-!
# Extension of a constructible bundle by one stratum

A bundle over the `(n + 1)`-simplex consists of its restriction to the last face and of the data
that concern its last stratum.

## Main definitions

* `HigherFusion.FibredBundle.TopStratum b E`: the data of a last stratum with the fibre `E` over the
  bundle `b`.
* `HigherFusion.FibredBundle.extend b d`: the bundle over the `(n + 1)`-simplex.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.FibredBundle

open ParameterSpace (cube IsSmooth isSmooth_fst)
open Region (face lower)

variable {P Q : ParameterSpace} {n : ℕ}

/-- Framed maps of equal parts of products with cubes. -/
theorem _root_.HigherFusion.FramedFamily.IsFramedMap.partCongr {W W' : FramedFamily P} {i j : ℕ}
    {S S₁ : Set ((P.prod (cube j)).Points W.dim)} {T T₁ : Set ((P.prod (cube i)).Points W'.dim)}
    {ρ : (P.prod (cube j)).Point → (P.prod (cube i)).Point} {C : Set (P.prod (cube j)).Point}
    {f : (P.prod (cube j)).Points W.dim → Fin W'.dim → ℝ}
    {F : (P.prod (cube j)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (H : (W.part S).IsFramedMap (W'.part T) ρ C f F) (hS : S₁ = S) (hT : T₁ = T) :
    (W.part S₁).IsFramedMap (W'.part T₁) ρ C f F := by
  subst hS hT
  exact H

/-- The data of a bundle over the `(n + 1)`-simplex that concern its last stratum, with the fibre
`E`, for the bundle `b` over the last face. -/
@[ext]
structure TopStratum {D : Fin (n + 1) → FramedFamily P} (b : FibredBundle D) (E : FramedFamily P)
    where
  /-- The points of the unzip of the last stratum. -/
  U : Set ((P.prod (cube (n + 1))).Points E.dim)
  /-- Its link maps. -/
  link : ∀ i : Fin (n + 1), (P.prod (cube (n + 1))).Points E.dim → Fin (D i).dim → ℝ
  /-- Their homotopies of frames. -/
  frame : Fin (n + 1) → (P.prod (cube (n + 1))).Points E.dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  exists_isOpen : ∃ O, IsOpen O ∧ U = O ∩ E.cubeSpace (n + 1)
  generic : ∀ x : (P.prod (cube (n + 1))).Points E.dim, (x.1, x.2.1) ∈ E.space →
    x.2 ∈ overStratum P (n + 1) → x ∈ U
  isFramedMap : ∀ i : Fin (n + 1), (E.part U).IsFramedMap ((D i).part (b.U i))
    (Prod.map id (lower i.2.le)) {b | b.2 ∈ face i (n + 1)} (link i) (frame i)
  trans : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ U, x.2.2 ∈ face i (n + 1) →
    x.2.2 ∈ face j (n + 1) → b.link i j h (link j x, x.2.1, lower j.2.le x.2.2) = link i x ∧
      ∀ t, b.frame i j h (link j x, x.2.1, lower j.2.le x.2.2) t * frame j x t = frame i x t

namespace TopStratum

variable {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D} {E : FramedFamily P}
  (d : TopStratum b E)

/-- The points of the unzip lie in the product. -/
theorem mem_cubeSpace {x : (P.prod (cube (n + 1))).Points E.dim} (hx : x ∈ d.U) :
    x ∈ E.cubeSpace (n + 1) :=
  have ⟨_, _, h⟩ := d.exists_isOpen
  (h.le hx).2

/-- The walls of the unzip lie in it. -/
theorem wall_subset : (E.part d.U).wall ⊆ (E.part d.U).space :=
  fun _ hx => ⟨(d.mem_cubeSpace hx.2).1, hx.2⟩

/-- The identity of the unzip of the last stratum. -/
theorem isFramedMap_last : (E.part d.U).IsFramedMap (E.part d.U) (Prod.map id (lower le_rfl))
    {b | b.2 ∈ face (n + 1) (n + 1)} (d.U.indicator Prod.fst) (d.U.indicator fun _ _ => 1) := by
  have H := FramedFamily.IsFramedMap.id (E.part d.U) {b | b.2 ∈ face (n + 1) (n + 1)} d.wall_subset
  have e : {x ∈ (E.part d.U).space | x.2 ∈ {b : (P.prod (cube (n + 1))).Point |
      b.2 ∈ face (n + 1) (n + 1)}} = d.U := Set.ext fun x => ⟨fun hx => hx.1.2, fun hx =>
    have h := d.mem_cubeSpace hx
    ⟨⟨h.1, hx⟩, h.2, fun h => absurd h (lt_irrefl _)⟩⟩
  rw [e] at H
  exact H

variable {d} in
/-- Last strata with the same points and the same link maps and homotopies of frames on them are
equal. -/
theorem ext_of_mem {e : TopStratum b E} (hU : ∀ x, x ∈ d.U ↔ x ∈ e.U)
    (h : ∀ i : Fin (n + 1), ∀ x ∈ d.U, x.2.2 ∈ face i (n + 1) →
      d.link i x = e.link i x ∧ d.frame i x = e.frame i x) : d = e := by
  have H : ∀ i x, d.link i x = e.link i x ∧ d.frame i x = e.frame i x := fun i x => by
    by_cases hx : x ∈ d.U ∧ x.2.2 ∈ face i (n + 1)
    · exact h i x hx.1 hx.2
    · have h₁ := (d.isFramedMap i).eq_zero x fun k => hx ⟨k.1.2, k.2⟩
      have h₂ := (e.isFramedMap i).eq_zero x fun k => hx ⟨(hU x).2 k.1.2, k.2⟩
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact TopStratum.ext (Set.ext hU) (funext fun i => funext fun x => (H i x).1)
    (funext fun i => funext fun x => (H i x).2)

/-- The last stratum over the parameters `Q` given by one over `P`. -/
def pull (g : Q.Point → P.Point) (hg : IsSmooth g) : TopStratum (b.pull g hg) (E.pull g) where
  U := {x | (x.1, g x.2.1, x.2.2) ∈ d.U}
  link i x := d.link i (x.1, g x.2.1, x.2.2)
  frame i x := d.frame i (x.1, g x.2.1, x.2.2)
  exists_isOpen := by
    obtain ⟨O, hO, h⟩ := d.exists_isOpen
    have hc : Continuous fun x : (Q.prod (cube (n + 1))).Points E.dim =>
        (x.1, g x.2.1, x.2.2) := by
      have := hg.continuous
      fun_prop
    exact ⟨_, hO.preimage hc, Set.ext fun x => Set.ext_iff.1 h (x.1, g x.2.1, x.2.2)⟩
  generic _ hx hu := d.generic _ hx hu
  isFramedMap i := by
    have H := (d.isFramedMap i).pull (R := Q.prod (cube (n + 1))) (R' := Q.prod (cube i))
      (q' := Prod.map g id) (σ := Prod.map id (lower i.2.le))
      (ConstructibleBundle.isSmooth_pullParam hg (n + 1)) (fun _ _ => rfl) d.wall_subset
    exact H
  trans i j h _ hx := d.trans i j h _ hx

end TopStratum

variable {D : Fin (n + 1 + 1) → FramedFamily P}

/-- The bundle over the last face. -/
def init (b : FibredBundle D) : FibredBundle fun j : Fin (n + 1) => D j.castSucc where
  U j := b.U j.castSucc
  link i j := b.link i.castSucc j.castSucc
  frame i j := b.frame i.castSucc j.castSucc
  exists_isOpen j := b.exists_isOpen j.castSucc
  generic j := b.generic j.castSucc
  isFramedMap i j := b.isFramedMap i.castSucc j.castSucc
  refl j := b.refl j.castSucc
  trans i j k := b.trans i.castSucc j.castSucc k.castSucc

/-- The data of a bundle that concern its last stratum. -/
def top (b : FibredBundle D) : TopStratum b.init (D (Fin.last _)) where
  U := b.U (Fin.last _)
  link i := b.link i.castSucc (Fin.last _) (Fin.le_last _)
  frame i := b.frame i.castSucc (Fin.last _) (Fin.le_last _)
  exists_isOpen := b.exists_isOpen (Fin.last _)
  generic := b.generic (Fin.last _)
  isFramedMap i := b.isFramedMap i.castSucc (Fin.last _) (Fin.le_last _)
  trans i j h := b.trans i.castSucc j.castSucc (Fin.last _) h (Fin.le_last _)

section

variable (b : FibredBundle fun j : Fin (n + 1) => D j.castSucc) (d : TopStratum b (D (Fin.last _)))

/-- The points of the unzips of an extension. -/
def extendSet : ∀ j : Fin (n + 1 + 1), Set ((P.prod (cube j)).Points (D j).dim) :=
  Fin.lastCases (motive := fun j => Set ((P.prod (cube j)).Points (D j).dim)) d.U fun j => b.U j

/-- The link maps of an extension. -/
def extendLink : ∀ j i : Fin (n + 1 + 1), i ≤ j →
    (P.prod (cube j)).Points (D j).dim → Fin (D i).dim → ℝ :=
  Fin.lastCases (fun i _ => Fin.lastCases (motive := fun i =>
      (P.prod (cube (n + 1))).Points (D (Fin.last _)).dim → Fin (D i).dim → ℝ)
    (d.U.indicator Prod.fst) d.link i)
    fun j i h => b.link ⟨i, (Fin.le_def.1 h).trans_lt j.2⟩ j h

/-- Their homotopies of frames. -/
def extendFrame : ∀ j i : Fin (n + 1 + 1), i ≤ j →
    (P.prod (cube j)).Points (D j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  Fin.lastCases (fun i _ => Fin.lastCases (motive := fun _ =>
      (P.prod (cube (n + 1))).Points (D (Fin.last _)).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    (d.U.indicator fun _ _ => 1) d.frame i)
    fun j i h => b.frame ⟨i, (Fin.le_def.1 h).trans_lt j.2⟩ j h

/-- The points of the last unzip. -/
theorem extendSet_last : extendSet b d (Fin.last _) = d.U :=
  Fin.lastCases_last ..

/-- The points of the other unzips. -/
theorem extendSet_castSucc (j : Fin (n + 1)) : extendSet b d j.castSucc = b.U j :=
  Fin.lastCases_castSucc ..

/-- The bundle over the `(n + 1)`-simplex with a given last stratum. -/
def extend : FibredBundle D where
  U := b.extendSet d
  link i j := b.extendLink d j i
  frame i j := b.extendFrame d j i
  exists_isOpen := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [extendSet, Fin.lastCases_last]
      exact d.exists_isOpen
    · simp only [extendSet, Fin.lastCases_castSucc]
      exact b.exists_isOpen j
  generic := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [extendSet, Fin.lastCases_last]
      exact d.generic
    · simp only [extendSet, Fin.lastCases_castSucc]
      exact b.generic j
  isFramedMap i j h := by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        simp only [extendLink, extendFrame, Fin.lastCases_last]
        exact d.isFramedMap_last.partCongr (extendSet_last b d) (extendSet_last b d)
      | cast i =>
        simp only [extendLink, extendFrame, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (d.isFramedMap i).partCongr (extendSet_last b d) (extendSet_castSucc b d i)
    | cast j =>
      have hi : (i : ℕ) < n + 1 := (Fin.le_def.1 h).trans_lt j.2
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i := ⟨⟨i, hi⟩, rfl⟩
      simp only [extendLink, extendFrame, Fin.lastCases_castSucc]
      exact (b.isFramedMap i j h).partCongr (extendSet_castSucc b d j) (extendSet_castSucc b d i)
  refl := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [extendSet, extendLink, extendFrame, Fin.lastCases_last]
      exact fun x hx => ⟨indicator_of_mem hx _, fun t => congrFun (indicator_of_mem hx _) t⟩
    · simp only [extendSet, extendLink, extendFrame, Fin.lastCases_castSucc]
      exact b.refl j
  trans i j k h h' := by
    induction k using Fin.lastCases with
    | last =>
      rw [extendSet_last]
      induction j using Fin.lastCases with
      | last =>
        intro x hx _ _
        have e₁ : d.U.indicator Prod.fst x = x.1 := indicator_of_mem hx _
        have e₂ : d.U.indicator (fun _ (_ : unitInterval) => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x =
          fun _ => 1 := indicator_of_mem hx _
        simp only [extendLink, extendFrame, Fin.lastCases_last, e₁, e₂, mul_one]
        exact ⟨rfl, fun t => rfl⟩
      | cast j =>
        obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
          ⟨⟨i, (Fin.le_def.1 h).trans_lt j.2⟩, rfl⟩
        simp only [extendLink, extendFrame, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact d.trans i j h
    | cast k =>
      have hj : (j : ℕ) < n + 1 := (Fin.le_def.1 h').trans_lt k.2
      obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 1), j'.castSucc = j := ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
        ⟨⟨i, (Fin.le_def.1 h).trans_lt hj⟩, rfl⟩
      rw [extendSet_castSucc]
      simp only [extendLink, extendFrame, Fin.lastCases_castSucc]
      exact b.trans i j k h h'

/-- The points of the unzips of an extension. -/
theorem mem_extend_last {x : (P.prod (cube (n + 1))).Points (D (Fin.last _)).dim} :
    x ∈ (extend b d).U (Fin.last _) ↔ x ∈ d.U :=
  iff_of_eq (congrArg (x ∈ ·) (extendSet_last b d))

/-- The restriction of an extension to the last face. -/
theorem init_extend : (extend b d).init = b := by
  refine ext_of_mem (fun j x => iff_of_eq (congrArg (x ∈ ·) (extendSet_castSucc b d j)))
    fun i j h x hx hi => ?_
  dsimp only [init, extend, extendLink, extendFrame]
  simp only [Fin.lastCases_castSucc]
  exact ⟨rfl, rfl⟩

/-- The link maps of the last stratum of an extension. -/
theorem link_extend_last (i : Fin (n + 1)) :
    (extend b d).link i.castSucc (Fin.last _) (Fin.le_last _) = d.link i ∧
      (extend b d).frame i.castSucc (Fin.last _) (Fin.le_last _) = d.frame i := by
  constructor <;>
    simp only [extend, extendLink, extendFrame, Fin.lastCases_last, Fin.lastCases_castSucc]

end

/-- A bundle consists of its last face and its last stratum. -/
theorem extend_init_top (b : FibredBundle D) : extend b.init b.top = b := by
  have hU : ∀ j x, x ∈ (extend b.init b.top).U j ↔ x ∈ b.U j := by
    refine Fin.lastCases (fun x => ?_) fun j x => ?_
    · exact iff_of_eq (congrArg (x ∈ ·) (extendSet_last b.init b.top))
    · exact iff_of_eq (congrArg (x ∈ ·) (extendSet_castSucc b.init b.top j))
  refine ext_of_mem hU fun i j h x hx hi => ?_
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      have h₁ := (extend b.init b.top).refl _ x hx
      have h₂ := b.refl _ x ((hU _ x).1 hx)
      exact ⟨h₁.1.trans h₂.1.symm, funext fun t => (h₁.2 t).trans (h₂.2 t).symm⟩
    | cast i =>
      have H := link_extend_last b.init b.top i
      exact ⟨congrFun H.1 x, congrFun H.2 x⟩
  | cast j =>
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
      ⟨⟨i, (Fin.le_def.1 h).trans_lt j.2⟩, rfl⟩
    have H := init_extend b.init b.top
    exact ⟨congrArg (fun c => c.link i j h x) H, congrArg (fun c => c.frame i j h x) H⟩

/-- A bundle is an extension if its last face and its last stratum are the given ones. -/
theorem eq_extend {b : FibredBundle fun j : Fin (n + 1) => D j.castSucc}
    {d : TopStratum b (D (Fin.last _))} {c : FibredBundle D} (hb : c.init = b)
    (hU : ∀ x, x ∈ c.U (Fin.last _) ↔ x ∈ d.U)
    (h : ∀ i : Fin (n + 1), ∀ x ∈ d.U, x.2.2 ∈ face i (n + 1) →
      c.link i.castSucc (Fin.last _) (Fin.le_last _) x = d.link i x ∧
        c.frame i.castSucc (Fin.last _) (Fin.le_last _) x = d.frame i x) : c = extend b d := by
  subst hb
  have e : c.top = d := TopStratum.ext_of_mem hU fun i x hx => h i x ((hU x).1 hx)
  exact c.extend_init_top.symm.trans (congrArg _ e)

/-- Extension commutes with pulling back along maps of the parameters. -/
theorem pull_extend (b : FibredBundle fun j : Fin (n + 1) => D j.castSucc)
    (d : TopStratum b (D (Fin.last _))) (g : Q.Point → P.Point) (hg : IsSmooth g) :
    (extend b d).pull g hg = extend (D := fun j => (D j).pull g) (b.pull g hg) (d.pull g hg) := by
  refine eq_extend (congrArg (fun c => c.pull g hg) (init_extend b d))
    (fun x => mem_extend_last b d) fun i x _ _ => ?_
  have H := link_extend_last b d i
  exact ⟨congrFun H.1 _, congrFun H.2 _⟩

end HigherFusion.FibredBundle

end
