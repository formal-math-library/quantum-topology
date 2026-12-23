/-
The factors of all roots for junctions at all points.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSlots

/-!
# The factors of all roots

Let rings and corners carry labels of the pieces and junctions at all points that are flipped
along chords and middles. At each root both sheets are then matched, with the weights of the
inner ends of the two hexagons. Over all roots the rim factors leave the outer gaps over the rims,
the twists cancel between the tail and the head of each edge, and the couplings at the corners,
conjugate at fusion roots, leave one coupling for each point of a corner in the bottom sheet.

## Main definitions and results

* `LatticeConjectures.Modular.rootGap`: the outer gap of the root of a vertex.
* `LatticeConjectures.Modular.rootTerm`: the term of chains on the corners in the weight of a
  root.
* `LatticeConjectures.Modular.prod_roots_netWeight`: the product of the weights as a sum.
* `LatticeConjectures.Modular.prod_rootTerm`: the product of the terms.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB
open scoped ComplexConjugate

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A flipped junction has its gaps exchanged. -/
theorem Junction.flip_labels (J : Junction T) :
    J.flip.2.1 = J.2.2.1 ∧ J.flip.2.2.1 = J.2.1 :=
  ⟨rfl, rfl⟩

/-- The left ends of the pairs in the image of a word. -/
theorem leftEnds_map {α : Type w} [DecidableEq α] {φ σ σ' : α → α} (hφ : Function.Injective φ)
    (hσ : ∀ x, σ' (φ x) = φ (σ x)) (l : List α) :
    leftEnds σ' (l.map φ) = (leftEnds σ l).image φ := by
  have idx : ∀ (l : List α) x, (l.map φ).idxOf (φ x) = l.idxOf x := fun l x => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a = x
      · subst h; simp
      · rw [List.map_cons, List.idxOf_cons_ne _ (hφ.ne h), List.idxOf_cons_ne _ h, ih]
  ext z
  simp only [leftEnds, Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩, h⟩
    rw [hσ] at e
    rw [hσ, idx, idx] at h
    exact ⟨x, ⟨hx, hφ e ▸ hy, h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨σ x, hy, (hσ x).symm⟩, by rw [hσ, idx, idx]; exact h⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) {dir : E → D} (hdir : Γ.IsBranching dir)
  (lab : P → M)

/-- The outer gap of the root of a vertex in a sheet. -/
noncomputable def rootGap (v : V) (top : Bool) : L.Gap :=
  let r := (hdir.existsUnique_isRoot L.trivalent v).exists.choose
  outerGap L r (decide (dir (Γ.edge r) = r)) top

/-- The outer gap of a root is in its hexagon. -/
theorem rootGap_mem (v : V) (top : Bool) :
    Γ.vert (rootGap L hdir v top).1 = v ∧ (rootGap L hdir v top).2.2.1 = top :=
  ⟨(hdir.existsUnique_isRoot L.trivalent v).exists.choose_spec.1, rfl⟩

/-- The outer gap at the vertex of a root is that of the root. -/
theorem rootGap_vert {r : D} (hr : Γ.IsRoot dir r) (top : Bool) :
    rootGap L hdir (Γ.vert r) top = outerGap L r (decide (dir (Γ.edge r) = r)) top := by
  have h := (hdir.existsUnique_isRoot L.trivalent (Γ.vert r)).exists.choose_spec
  unfold rootGap
  rw [hdir.isRoot_unique L.trivalent h.1 h.2 hr]

include L hdir in
/-- Roots stand for vertices. -/
theorem bijective_vert_root :
    Function.Bijective fun r : {r // Γ.IsRoot dir r} => Γ.vert r.1 := by
  refine ⟨fun r r' h => Subtype.ext (hdir.isRoot_unique L.trivalent h r.2 r'.2), fun v => ?_⟩
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent v
  exact ⟨⟨r, hr⟩, hrv⟩

include L hdir in
/-- The darts are the roots and the darts after and before them. -/
theorem prod_roots_darts [Fintype V] {R : Type*} [CommMonoid R] (φ : D → R) :
    ∏ r : {r // Γ.IsRoot dir r}, φ r.1 * φ (Γ.rot r.1) * φ (Γ.rot (Γ.rot r.1)) = ∏ d, φ d := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ Γ.vert φ]
  refine Eq.trans ?_ ((Equiv.ofBijective _ (bijective_vert_root L hdir)).prod_comp _)
  refine Finset.prod_congr rfl fun r _ => ?_
  have hs : (Finset.univ.filter fun d => Γ.vert d = Γ.vert r.1) =
      {r.1, Γ.rot r.1, Γ.rot (Γ.rot r.1)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨L.trivalent.eq_or_eq_or_eq_of_vert_eq, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp [Γ.vert_rot_apply]
  rw [Equiv.ofBijective_apply, hs, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton,
    mul_assoc]
  · simpa using (L.trivalent.rot_rot_ne_rot r.1).symm
  · simp [(L.trivalent.rot_ne r.1).symm, (L.trivalent.rot_rot_ne r.1).symm]

/-- A root and its legs are the dart and the two others of its vertex. -/
theorem mul_legs {R : Type*} [CommMonoid R] (dir : E → D) (φ : D → R) (r : D) :
    φ r * φ (Γ.firstLeg dir r) * φ (Γ.secondLeg dir r) =
      φ r * φ (Γ.rot r) * φ (Γ.rot (Γ.rot r)) := by
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  split_ifs
  · rfl
  · exact mul_right_comm _ _ _

variable (dir)

open Classical in
/-- The term of chains on the corners in the weight of a root. -/
noncomputable def rootTerm (r : D) (out : Bool) (σ : ∀ e, NetRingIndex L act dir T lab e)
    (B : T.Braiding) (u : Junction T → Junction T → ℂ)
    (χ : CornerChains L act dir lab r out σ) : ℂ :=
  (rimFactor L act dir lab r σ : ℂ) * rimPhase L act dir lab r σ B *
    ((if Matched (vertexChord L out) (bottomWordChain L act dir lab r out σ χ) ∧
          Matched (vertexChord L out) (topWordChain L act dir lab r out σ χ)
        then (chordWeight (vertexChord L out) (bottomWordChain L act dir lab r out σ χ) : ℂ) *
          (chordWeight (vertexChord L out) (topWordChain L act dir lab r out σ χ) : ℂ)
        else 0) *
      (couplingProduct joinPoint u (cornerSheet L act r out 0 false) χ.1.1 χ.1.2 *
        couplingProduct joinPoint u (cornerSheet L act r out 1 false) χ.2.1.1 χ.2.1.2 *
        couplingProduct joinPoint u (cornerSheet L act r out 2 false) χ.2.2.1 χ.2.2.2))

variable {dir}

/-- The product over the roots of their weights is a sum over chains on all corners. -/
theorem prod_roots_netWeight (σ : ∀ e, NetRingIndex L act dir T lab e) (B : T.Braiding)
    (u : Junction T → Junction T → ℂ) :
    ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
        (if dir (Γ.edge r) = r
          then star (netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u)
          else netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u) =
      ∑ χ : ∀ r : {r // Γ.IsRoot dir r},
          CornerChains L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ,
        ∏ r : {r // Γ.IsRoot dir r},
          if dir (Γ.edge r.1) = r.1
          then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u (χ r))
          else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u (χ r) := by
  classical
  rw [Finset.prod_subtype (p := Γ.IsRoot dir) (Finset.univ.filter (Γ.IsRoot dir))
    (fun x => by simp)]
  refine Eq.trans (Finset.prod_congr rfl fun r _ => ?_) (Fintype.prod_sum
    fun (r : {r // Γ.IsRoot dir r})
      (c : CornerChains L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ) =>
      if dir (Γ.edge r.1) = r.1
      then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u c)
      else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u c)
  simp only [netWeight, rootTerm, Finset.mul_sum]
  split_ifs <;> simp only [star_sum]

variable {L act lab} {m : Quot L.AreAdjacent → M} {J : Γ.SidePoint L.mid L.corner → Junction T}

include hdir

/-! ### One root -/

open Classical in
/-- **The chord weights of a root** are those of the inner ends of its hexagon. -/
theorem chordWeight_vertexWord (hact : ∀ p, act p = true) (hfit : FitsPieces L lab m J)
    (hmid : MidsFlip L J) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) {top : Bool} (base : V → Bool → L.Gap)
    (hb : base (Γ.vert r) top = outerGap L r out top) {g h : M}
    {c : Chain T (pointLabel L lab) (vertexWord L act dir r out top) g h}
    (hc : HasJunctions c (slotJunction L J out)) :
    chordWeight (vertexChord L out) c =
      ∏ x ∈ (hexagonWord L r out top).toFinset.filter (IsInnerEnd L base),
        √(T.qdim (m (gapPiece L (gapAfter L x))) / T.qdim (m (gapPiece L (gapBefore L x)))) := by
  have hq : ∀ (t : Bool) (a : M), T.qdim (sheetLabel T t a) = T.qdim a := fun t a => by
    cases t <;> simp [sheetLabel, T.qdim_dual]
  set φ : Γ.SidePoint L.mid L.corner → Γ.SidePoint L.mid L.corner :=
    bif out then joinPoint else _root_.id with hφ
  have hinj : Function.Injective φ := by
    rw [hφ]
    cases out
    · exact Function.injective_id
    · exact Function.Involutive.injective joinPoint_joinPoint
  have hσ : ∀ x, vertexChord L out (φ x) = φ (L.chord x) := fun x => by
    cases out <;> simp [hφ, vertexChord, joinPoint_joinPoint]
  have hw := vertexWord_eq (L := L) (act := act) hdir hr hout top
  rw [selectPoints_eq_self hact] at hw
  revert c
  rw [hw]
  intro c hc
  rw [chordWeight_eq_prod _ ((nodup_hexagonWord r out top).map hinj), leftEnds_map hinj hσ,
    Finset.prod_image hinj.injOn,
    ← prod_leftEnds_eq (L := L) base r out top hb (fun g => T.qdim (m (gapPiece L g)))
      fun x _ => by rw [gapPiece_gapAfter]]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hx' := List.mem_toFinset.1 (Finset.mem_filter.1 hx).1
  have hj := hc (φ x) (List.mem_map_of_mem hx')
  rw [hφ, slotJunction_slotPoint hmid] at hj
  simp only [leftLabel, rightLabel, hφ, hj, Option.elim]
  cases out <;>
    simp [leftGap, rightGap, (hfit x).2.1, (hfit x).2.2, Junction.flip_labels, hq]

/-- At a root partners have the same junction. -/
theorem matched_vertexWord (hact : ∀ p, act p = true) (hmid : MidsFlip L J)
    (hchord : ∀ x, J (L.chord x) = Junction.flip (J x)) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) {top : Bool} {g h : M}
    {c : Chain T (pointLabel L lab) (vertexWord L act dir r out top) g h}
    (hc : HasJunctions c (slotJunction L J out)) : Matched (vertexChord L out) c := by
  classical
  have hσ : ∀ x, vertexChord L out ((bif out then joinPoint else _root_.id) x) =
      (bif out then joinPoint else _root_.id) (L.chord x) := fun x => by
    cases out <;> simp [vertexChord, joinPoint_joinPoint]
  have hw := vertexWord_eq (L := L) (act := act) hdir hr hout top
  rw [selectPoints_eq_self hact] at hw
  intro z hz
  rw [hw] at hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rw [hσ, hc _ (hw ▸ List.mem_map_of_mem (chord_mem_hexagonWord hx)), hc _ (hw ▸ hz),
    slotJunction_slotPoint hmid, slotJunction_slotPoint hmid, hchord]
  cases out <;> rfl

omit hdir in
/-- The couplings on one corner, conjugate at a fusion root, are those of its points in the
bottom sheet. -/
theorem couplingProduct_corner (hact : ∀ p, act p = true)
    {u : Junction T → Junction T → ℂ} (hflip : ∀ Jb Jt, u (Junction.flip Jb) (Junction.flip Jt) =
      conj (u Jb Jt))
    (r : D) (out : Bool) (i : Fin 3) {gb hb g h : M}
    {cb : Chain T (pointLabel L lab) (cornerSheet L act r out i false) gb hb}
    {ct : Chain T (pointLabel L lab) (cornerSheet L act r out i true) g h}
    (hcb : HasJunctions cb (slotJunction L J out)) (hct : HasJunctions ct (slotJunction L J out)) :
    (bif out then conj (couplingProduct joinPoint u (cornerSheet L act r out i false) cb ct)
      else couplingProduct joinPoint u (cornerSheet L act r out i false) cb ct) =
      ∏ k : Fin (L.corner (wordCorner Γ r out i)),
        u (J ⟨wordCorner Γ r out i, true, false, k⟩) (J ⟨wordCorner Γ r out i, true, true, k⟩) := by
  classical
  set S := slotJunction L J out with hS
  set d := wordCorner Γ r out i with hd
  have hw : cornerSheet L act r out i false = sideWord L d true out out :=
    selectPoints_eq_self hact _
  have h1 : couplingProduct joinPoint u (cornerSheet L act r out i false) cb ct =
      ((cornerSheet L act r out i false).map fun x => u (S x) (S (joinPoint x))).prod := by
    refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
    rw [hcb x hx, hct _ (List.mem_map_of_mem hx)]
  have h2 : ∀ (t : Bool) (f : Γ.SidePoint L.mid L.corner → ℂ),
      ((sideWord L d true t t).map f).prod = ∏ k : Fin (L.corner d), f ⟨d, true, t, k⟩ :=
    fun t f => by
    cases t <;>
      simp only [sideWord, cond_false, cond_true, List.map_reverse, List.prod_reverse,
        List.map_map] <;>
      exact (Fin.prod_univ_def _).symm
  rw [h1, hw, h2]
  cases out
  · simp [hS, slotJunction, joinPoint]
  · rw [cond_true, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [hS, slotJunction, joinPoint, hflip]

open Classical in
/-- **The term of one root**, conjugate when the root goes out. -/
theorem rootTerm_eq (hact : ∀ p, act p = true) (hfit : FitsPieces L lab m J) (hmid : MidsFlip L J)
    (hchord : ∀ x, J (L.chord x) = Junction.flip (J x))
    {u : Junction T → Junction T → ℂ} (hflip : ∀ Jb Jt, u (Junction.flip Jb) (Junction.flip Jt) =
      conj (u Jb Jt))
    {r : D} (hr : Γ.IsRoot dir r) {out : Bool} (hout : dir (Γ.edge r) = r ↔ out = true)
    {σ : ∀ e, NetRingIndex L act dir T lab e} (B : T.Braiding)
    {χ : CornerChains L act dir lab r out σ} (base : V → Bool → L.Gap)
    (hb : ∀ t, base (Γ.vert r) t = outerGap L r out t)
    (hbot : HasJunctions (bottomWordChain L act dir lab r out σ χ) (slotJunction L J out))
    (htop : HasJunctions (topWordChain L act dir lab r out σ χ) (slotJunction L J out))
    (hχ : HasJunctions χ.1.1 (slotJunction L J out) ∧ HasJunctions χ.1.2 (slotJunction L J out) ∧
      HasJunctions χ.2.1.1 (slotJunction L J out) ∧ HasJunctions χ.2.1.2 (slotJunction L J out) ∧
      HasJunctions χ.2.2.1 (slotJunction L J out) ∧
      HasJunctions χ.2.2.2 (slotJunction L J out)) :
    let C : D → ℂ := fun d => ∏ k : Fin (L.corner d),
      u (J ⟨d, true, false, k⟩) (J ⟨d, true, true, k⟩)
    (bif out then star (rootTerm L act dir lab r out σ B u χ)
      else rootTerm L act dir lab r out σ B u χ) =
      (rimFactor L act dir lab r σ : ℂ) *
        (bif out then star (rimPhase L act dir lab r σ B) else rimPhase L act dir lab r σ B) *
        (∏ t : Bool, ((∏ x ∈ (hexagonWord L r out t).toFinset.filter (IsInnerEnd L base),
          √(T.qdim (m (gapPiece L (gapAfter L x))) / T.qdim (m (gapPiece L (gapBefore L x)))) :
            ℝ) : ℂ)) *
        (C r * C (Γ.rot r) * C (Γ.rot (Γ.rot r))) := by
  intro C
  obtain ⟨a, a', c, c', e, e'⟩ := hχ
  rw [rootTerm, if_pos ⟨matched_vertexWord hdir hact hmid hchord hr hout hbot,
      matched_vertexWord hdir hact hmid hchord hr hout htop⟩,
    chordWeight_vertexWord hdir hact hfit hmid hr hout base (hb false) hbot,
    chordWeight_vertexWord hdir hact hfit hmid hr hout base (hb true) htop, Fintype.prod_bool]
  have h0 : _ = C (wordCorner Γ r out 0) := couplingProduct_corner hact hflip r out 0 a a'
  have h1 : _ = C (wordCorner Γ r out 1) := couplingProduct_corner hact hflip r out 1 c c'
  have h2 : _ = C (wordCorner Γ r out 2) := couplingProduct_corner hact hflip r out 2 e e'
  cases out <;>
    simp only [cond_true, cond_false, wordCorner, Matrix.cons_val] at h0 h1 h2 ⊢ <;>
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, h0, h1, h2] <;>
    ring

/-! ### All roots -/

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The rim factors of all roots** leave the outer gaps over the rims. -/
theorem prod_rimFactor (hL : L.IsCellulation) (σ : ∀ e, NetRingIndex L act dir T lab e)
    (hg : ∀ e, (σ e).1 = m (rimPiece L (dir e)))
    (hh : ∀ e, (σ e).2.1 = m (rimPiece L (Γ.flip (dir e)))) :
    ∏ r : {r // Γ.IsRoot dir r}, rimFactor L act dir lab r.1 σ =
      (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
        ∏ d, T.qdim (m (rimPiece L d)) := by
  set q : D → ℝ := fun d => T.qdim (m (rimPiece L d)) with hq
  have hq0 : ∀ d, 0 < q d := fun d => T.qdim_pos _
  have hpair : ∀ d, T.qdim (σ (Γ.edge d)).1 * T.qdim (σ (Γ.edge d)).2.1 =
      q d * q (Γ.flip d) := fun d => by
    rw [congrArg T.qdim (hg _), congrArg T.qdim (hh _)]
    by_cases hd : dir (Γ.edge d) = d
    · rw [hd]
    · rw [hdir.dir_edge_eq_flip hd, Γ.flip_flip, mul_comm]
  have houter : ∀ r : {r // Γ.IsRoot dir r}, T.qdim (σ (Γ.edge r.1)).2.1 ^ 2 =
      ∏ t, T.qdim (m (gapPiece L (rootGap L hdir (Γ.vert r.1) t))) := fun r => by
    rw [congrArg T.qdim (hh _), Fintype.prod_bool, rootGap_vert L hdir r.2, rootGap_vert L hdir r.2,
      gapPiece_outerGap L hL, gapPiece_outerGap L hL, sq]
    by_cases ho : dir (Γ.edge r.1) = r.1
    · simp [ho]
    · rw [decide_eq_false ho, hdir.dir_edge_eq_flip ho]
      simp [Γ.flip_flip]
  have hnum : ∏ r : {r // Γ.IsRoot dir r},
      ∏ t, T.qdim (m (gapPiece L (rootGap L hdir (Γ.vert r.1) t))) =
      ∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2))) := by
    rw [Fintype.prod_prod_type]
    exact Fintype.prod_equiv (Equiv.ofBijective _ (bijective_vert_root L hdir)) _ _ fun _ => rfl
  simp only [rimFactor, hpair, houter]
  rw [Finset.prod_div_distrib, hnum, ← Real.sqrt_prod]
  swap
  · intro r _
    have h := fun d => (hq0 d).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))
      (mul_nonneg (h _) (h _))
  congr 1
  rw [Finset.prod_congr rfl fun r _ => mul_legs dir (fun d => q d * q (Γ.flip d)) r.1,
    prod_roots_darts L hdir fun d => q d * q (Γ.flip d), Finset.prod_mul_distrib,
    show ∏ d, q (Γ.flip d) = ∏ d, q d from Equiv.prod_comp Γ.flip q,
    Real.sqrt_mul_self (Finset.prod_nonneg fun d _ => (hq0 d).le)]

omit [Fintype P] in
/-- **The twists of all roots cancel.** -/
theorem prod_rimPhase (σ : ∀ e, NetRingIndex L act dir T lab e) (B : T.Braiding) :
    ∏ r : {r // Γ.IsRoot dir r},
        (if dir (Γ.edge r.1) = r.1 then star (rimPhase L act dir lab r.1 σ B)
          else rimPhase L act dir lab r.1 σ B) = 1 := by
  classical
  set ψ : D → ℂ := fun d => if dir (Γ.edge d) = d then T.topologicalSpin B (σ (Γ.edge d)).1
    else star (T.topologicalSpin B (σ (Γ.edge d)).1) with hψ
  have hroot : ∀ r : {r // Γ.IsRoot dir r},
      (if dir (Γ.edge r.1) = r.1 then star (rimPhase L act dir lab r.1 σ B)
          else rimPhase L act dir lab r.1 σ B) =
        ψ r.1 * ψ (Γ.firstLeg dir r.1) * ψ (Γ.secondLeg dir r.1) := by
    rintro ⟨r, h1, h2⟩
    set θ : D → ℂ := fun d => T.topologicalSpin B (σ (Γ.edge d)).1 with hθ
    change (if dir (Γ.edge r) = r
      then star (star (θ r) * (θ (Γ.firstLeg dir r) * θ (Γ.secondLeg dir r)))
      else star (θ r) * (θ (Γ.firstLeg dir r) * θ (Γ.secondLeg dir r))) = _
    simp only [hψ]
    by_cases ho : dir (Γ.edge r) = r
    · rw [show Γ.firstLeg dir r = Γ.rot r from if_pos ho,
        show Γ.secondLeg dir r = Γ.rot (Γ.rot r) from if_pos ho, if_pos ho, if_pos ho,
        if_neg (h1.1 ho), if_neg (h2.1 ho)]
      simp only [hθ, star_mul', star_star, mul_assoc]
    · rw [show Γ.firstLeg dir r = Γ.rot (Γ.rot r) from if_neg ho,
        show Γ.secondLeg dir r = Γ.rot r from if_neg ho, if_neg ho, if_neg ho,
        if_pos (not_not.1 fun h => ho (h1.2 h)), if_pos (not_not.1 fun h => ho (h2.2 h))]
      simp only [hθ, mul_assoc]
  rw [Finset.prod_congr rfl fun r _ => (hroot r).trans (mul_legs dir ψ r.1),
    prod_roots_darts L hdir ψ, Γ.prod_darts_eq_prod_edges hdir.1 ψ]
  refine Finset.prod_eq_one fun e _ => ?_
  have hf : dir (Γ.edge (Γ.flip (dir e))) ≠ Γ.flip (dir e) := by
    rw [Γ.edge_flip_apply, hdir.1 e]
    exact (Γ.flip_ne _).symm
  simp only [hψ, if_neg hf, hdir.1 e, if_true]
  rw [show (σ (Γ.edge (Γ.flip (dir e)))).1 = (σ (Γ.edge (dir e))).1 by rw [Γ.edge_flip_apply]]
  rw [mul_comm, Braiding.star_topologicalSpin_mul]

open Classical in
/-- **The terms of all roots.** The roots of the ratios at the inner ends times the outer gaps over
the rims, and a coupling for each point of a corner in the bottom sheet. -/
theorem prod_rootTerm (hact : ∀ p, act p = true) (hL : L.IsCellulation)
    {X : NetStates L act dir T lab} (hX : CarriesJunctions L act dir lab X m J)
    (hfit : FitsPieces L lab m J) (hmid : MidsFlip L J)
    (hchord : ∀ x, J (L.chord x) = Junction.flip (J x)) (B : T.Braiding)
    {u : Junction T → Junction T → ℂ} (hflip : ∀ Jb Jt, u (Junction.flip Jb) (Junction.flip Jt) =
      conj (u Jb Jt)) :
    ∏ r : {r // Γ.IsRoot dir r},
        (if dir (Γ.edge r.1) = r.1
          then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r))
          else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r)) =
      (((∏ x : {x // IsInnerEnd L (rootGap L hdir) x},
            √(T.qdim (m (gapPiece L (gapAfter L x.1))) /
              T.qdim (m (gapPiece L (gapBefore L x.1))))) *
          (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
          ∏ d, T.qdim (m (rimPiece L d)) : ℝ) : ℂ) *
        ∏ y ∈ Finset.univ.filter
            (fun y : Γ.SidePoint L.mid L.corner => y.2.1 = true ∧ y.2.2.1 = false),
          u (J y) (J (joinPoint y)) := by
  set Q : Γ.SidePoint L.mid L.corner → ℝ := fun x =>
    √(T.qdim (m (gapPiece L (gapAfter L x))) / T.qdim (m (gapPiece L (gapBefore L x))))
  set I : {r // Γ.IsRoot dir r} → Bool → ℝ := fun r t =>
    ∏ x ∈ (hexagonWord L r.1 (decide (dir (Γ.edge r.1) = r.1)) t).toFinset.filter
      (IsInnerEnd L (rootGap L hdir)), Q x
  set C : D → ℂ := fun d => ∏ k : Fin (L.corner d),
    u (J ⟨d, true, false, k⟩) (J ⟨d, true, true, k⟩)
  have hterm : ∀ r : {r // Γ.IsRoot dir r},
      (if dir (Γ.edge r.1) = r.1
          then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r))
          else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r)) =
        (rimFactor L act dir lab r.1 X.1 : ℂ) *
          (if dir (Γ.edge r.1) = r.1 then star (rimPhase L act dir lab r.1 X.1 B)
            else rimPhase L act dir lab r.1 X.1 B) * (∏ t, (I r t : ℂ)) *
          (C r.1 * C (Γ.rot r.1) * C (Γ.rot (Γ.rot r.1))) := by
    intro r
    have h := rootTerm_eq hdir hact hfit hmid hchord hflip r.2
      (out := decide (dir (Γ.edge r.1) = r.1)) (by simp) B (rootGap L hdir)
      (rootGap_vert L hdir r.2) (hX.hasJunctions_wordChain hdir hmid r).1
      (hX.hasJunctions_wordChain hdir hmid r).2 (hX.2 r)
    simpa only [Bool.cond_decide] using h
  rw [Finset.prod_congr rfl fun r _ => hterm r, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, prod_rimPhase hdir, mul_one, prod_roots_darts L hdir C]
  congr 1
  · have hinner : ∏ r : {r // Γ.IsRoot dir r}, ∏ t, I r t =
        ∏ x : {x // IsInnerEnd L (rootGap L hdir) x}, Q x.1 := by
      let e := Equiv.ofBijective _ (bijective_vert_root L hdir)
      refine Eq.trans ?_ (prod_hexagons_innerEnds (rootGap L hdir) (fun v => (e.symm v).1)
        (fun v => congrArg id (e.apply_symm_apply v))
        (fun v => decide (dir (Γ.edge (e.symm v).1) = (e.symm v).1)) Q)
      rw [Fintype.prod_prod_type]
      exact Fintype.prod_equiv e _ _ fun r => by
        simp only [e.symm_apply_apply]
        rfl
    rw [← hinner, mul_div_assoc, ← prod_rimFactor hdir hL X.1 (fun e => (hX.1 e).1)
      fun e => (hX.1 e).2.1]
    push_cast
    ring
  · simp [C, Fintype.prod_sigma, Finset.prod_filter, joinPoint]

end LatticeConjectures.Modular
