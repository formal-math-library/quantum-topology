import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeEdge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeNetwork
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.RawChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeJunctions

/-!
# The link of an edge between junctions in time

Between chains of junctions in the order of time at its two darts the link of an edge is the
weight of the junctions on the edge times their bends.

## Main results

* `LatticeConjectures.Modular.prod_passStep_eq_rawVec`: passages on lists of junctions.
* `LatticeConjectures.Modular.scalarOf_timeLink`: the link of an edge.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

section Chains

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {α : Type*} {pt : α → M × Bool}

/-- Chains with the same junctions and the same gap on their right are equal. -/
theorem eq_of_chainJunctions_eq : ∀ {l : List α} {g g' h : M} (c : Chain T pt l g h)
    (c' : Chain T pt l g' h), chainJunctions c = chainJunctions c' → g = g' ∧ c ≍ c'
  | [], g, g', h, ⟨⟨⟩, e⟩, ⟨⟨⟩, e'⟩, _ => by
    subst e e'
    exact ⟨rfl, HEq.rfl⟩
  | a :: l, g, g', h, ⟨k, φ, c⟩, ⟨k', φ', c'⟩, e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    have := Junction.raw_injective (T := T) (pt a) (a₁ := ⟨g, k, φ⟩) (a₂ := ⟨g', k', φ'⟩) e₁
    cases this
    obtain ⟨-, hc⟩ := eq_of_chainJunctions_eq c c' e₂
    cases hc
    exact ⟨rfl, HEq.rfl⟩

/-- The junctions of a chain carry the labels of their points. -/
theorem fst_mem_chainJunctions : ∀ {l : List α} {g h : M} (c : Chain T pt l g h),
    ∀ j ∈ chainJunctions c, ∃ a ∈ l, j.1 = (pt a).1
  | [], _, _, _, _, hj => absurd hj List.not_mem_nil
  | a :: _, _, _, ⟨_, _, c⟩, _, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, e⟩ := fst_mem_chainJunctions c _ hj
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- Lists of junctions evaluate as their chains. -/
theorem scalarOf_rawVec {l l' : List α} {g g' a : M} (c : Chain T pt l g a)
    (c' : Chain T pt l' g' a) {js js' : List (Σ a b c, T.V a b c)} (hc : chainJunctions c = js)
    (hc' : chainJunctions c' = js') (F : pointsObj T pt l ⟶ pointsObj T pt l') :
    scalarOf (rawVec pt l js a ≫ F ▷ simpleObj T a ≫ adjointHom (rawVec pt l' js' a)) =
      scalarOf (chainVec c ≫ F ▷ simpleObj T a ≫ adjointHom (chainVec c')) := by
  subst hc hc'
  have key : ∀ (t t' : M) (u : simpleObj T t ⟶ pointsObj T pt l ⊗ simpleObj T a)
      (u' : simpleObj T t' ⟶ pointsObj T pt l' ⊗ simpleObj T a), t = g → t' = g' →
      simpleMap T g t ≫ u = chainVec c → simpleMap T g' t' ≫ u' = chainVec c' →
      scalarOf (u ≫ F ▷ simpleObj T a ≫ adjointHom u') =
        scalarOf (chainVec c ≫ F ▷ simpleObj T a ≫ adjointHom (chainVec c')) := by
    rintro t t' u u' rfl rfl e e'
    rw [← e, ← e', simpleMap_self, simpleMap_self, Category.id_comp, Category.id_comp]
  exact key _ _ _ _ (rawTop_chain c) (rawTop_chain c') (rawVec_chain c) (rawVec_chain c')

/-- Two chains on one word are orthonormal, read by their junctions. -/
theorem scalarOf_rawVec_eqToHom {l l' : List α} (h : l = l') {g g' a : M} (c : Chain T pt l g a)
    (c' : Chain T pt l' g' a) {js js' : List (Σ a b c, T.V a b c)} (hc : chainJunctions c = js)
    (hc' : chainJunctions c' = js') :
    scalarOf (rawVec pt l js a ≫ eqToHom (congrArg (pointsObj T pt) h) ▷ simpleObj T a ≫
        adjointHom (rawVec pt l' js' a)) = if js = js' then 1 else 0 := by
  rw [scalarOf_rawVec c c' hc hc']
  subst h
  rw [eqToHom_refl, id_whiskerRight, Category.id_comp]
  by_cases hg : g = g'
  · subst hg
    rw [chainVec_comp_adjointHom, scalarOf_smul_id]
    refine if_congr ⟨fun e => by rw [← hc, ← hc', e], fun e => ?_⟩ rfl rfl
    exact eq_of_heq (eq_of_chainJunctions_eq c c' (hc.trans (e.trans hc'.symm))).2
  · rw [hom_simpleObj_eq_zero hg (chainVec c ≫ adjointHom (chainVec c')), scalarOf_zero,
      if_neg fun e => hg (eq_of_chainJunctions_eq c c' (hc.trans (e.trans hc'.symm))).1]

/-- **The passages of an edge on lists of junctions.** -/
theorem prod_passStep_eq_rawVec (o : α → Bool) (x : α) (front back : α → Σ a b c, T.V a b c)
    {l : List α} (hl : ∀ q ∈ l, (pt q).1 = (pt x).1) {g g' a : M} {z y : Σ a b c, T.V a b c}
    (cf : Chain T pt (x :: l) g a) (hf : chainJunctions cf = z :: l.map front)
    (cb : Chain T pt (l ++ [x]) g' a) (hb : chainJunctions cb = l.map back ++ [y]) :
    letI := B.braidedCategory
    (l.map fun q => passStep B (pt x) (pt q) (o q) (front q) (back q)).prod z y =
      orientHom (pt x) (scalarOf (rawVec pt (x :: l) (z :: l.map front) a ≫
        passFront (fun q => pointObj T (pt q)) o x l ▷ simpleObj T a ≫
          adjointHom (rawVec pt (l ++ [x]) (l.map back ++ [y]) a))) := by
  let _ := B.braidedCategory
  rw [scalarOf_rawVec cf cb hf hb]
  obtain ⟨k, φ, d⟩ := cf
  obtain ⟨hz, hd⟩ := List.cons.inj hf
  obtain ⟨⟨j, d', h', φ', ⟨⟨⟩, rfl⟩⟩, rfl⟩ := (chainAppend T pt l [x] g' a).surjective cb
  rw [chainJunctions_chainAppend] at hb
  obtain ⟨hd', hy⟩ := List.append_inj' hb rfl
  obtain ⟨hy, -⟩ := List.cons.inj hy
  subst hz hy
  by_cases hg : g = g'
  · subst hg
    exact prod_passStep_eq B o x front back hl φ d d' φ' hd hd'
  · refine Eq.trans ?_ (congrArg (fun m => orientHom (pt x) (scalarOf m))
      (hom_simpleObj_eq_zero hg _).symm)
    rw [scalarOf_zero, map_zero]
    by_contra hne
    obtain ⟨g₁, k₁, j₁, h₁, φ₁, d₁, d₁', φ₁', e₁, e₂, e₃, e₄⟩ :=
      exists_of_prod_passStep_ne_zero o x front back hl rfl hne
    have h₃ := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨g, k, φ⟩) (a₂ := ⟨g₁, k₁, φ₁⟩) e₃
    have h₄ := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨_, _, φ'⟩) (a₂ := ⟨_, _, φ₁'⟩) e₄
    cases h₃
    cases h₄
    exact hg (eq_of_chainJunctions_eq d' d₁' (hd'.trans e₂.symm)).1.symm

/-- The passages along equal words, their points named by the indices of a list. -/
theorem prod_passStep_eq_rawVec_map {ι : Type*} (o : α → Bool) (x : α) (f : ι → α)
    (hinj : Function.Injective f) (front back : ι → Σ a b c, T.V a b c) (l : List ι)
    (hl : ∀ i ∈ l, (pt (f i)).1 = (pt x).1) {t t' w : List α} (hw : w = l.map f) (h : t = x :: w)
    (h' : w ++ [x] = t') {g g' a : M} {z y : Σ a b c, T.V a b c}
    (cf : Chain T pt t g a) (hf : chainJunctions cf = z :: l.map front)
    (cb : Chain T pt t' g' a) (hb : chainJunctions cb = l.map back ++ [y]) :
    letI := B.braidedCategory
    (l.map fun i => passStep B (pt x) (pt (f i)) (o (f i)) (front i) (back i)).prod z y =
      orientHom (pt x) (scalarOf (rawVec pt t (z :: l.map front) a ≫
        (eqToHom (congrArg (pointsObj T pt) h) ≫
          passFront (fun q => pointObj T (pt q)) o x w ≫
            eqToHom (congrArg (pointsObj T pt) h')) ▷ simpleObj T a ≫
          adjointHom (rawVec pt t' (l.map back ++ [y]) a))) := by
  let _ := B.braidedCategory
  subst h h' hw
  have hcomp : ∀ (G : ι → Σ a b c, T.V a b c),
      (l.map f).map (Function.extend f G fun _ => z) = l.map G := fun G => by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hinj.extend_apply _ _ i
  have key := prod_passStep_eq_rawVec (B := B) (pt := pt) o x
    (Function.extend f front fun _ => z) (Function.extend f back fun _ => z) (l := l.map f)
    (fun q hq => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq; exact hl i hi) (z := z) (y := y)
    cf (by rw [hcomp]; exact hf) cb (by rw [hcomp]; exact hb)
  simp only [List.map_map, Function.comp_def, hinj.extend_apply] at key
  rw [key]
  simp only [eqToHom_refl]
  erw [Category.comp_id, Category.id_comp]
  have gen : ∀ {js js' ks ks' : List (Σ a b c, T.V a b c)} (_ : js = ks) (_ : js' = ks'),
      scalarOf (rawVec pt (x :: l.map f) (z :: js) a ≫
          passFront (fun q => pointObj T (pt q)) o x (l.map f) ▷ simpleObj T a ≫
            adjointHom (rawVec pt (l.map f ++ [x]) (js' ++ [y]) a)) =
        scalarOf (rawVec pt (x :: l.map f) (z :: ks) a ≫
          passFront (fun q => pointObj T (pt q)) o x (l.map f) ▷ simpleObj T a ≫
            adjointHom (rawVec pt (l.map f ++ [x]) (ks' ++ [y]) a)) := by
    rintro js js' _ _ rfl rfl
    rfl
  exact congrArg _ (gen (hcomp front) (hcomp back))

end Chains

section Edge

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}}
  {p : P} {s : M} {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c}

omit [DecidableEq E] in
/-- The crossings of a curve are distinct points of the bundles. -/
theorem edgePoint_entryPoint_injective :
    Function.Injective fun i : Fin (L.visitCount p) => edgePoint L b.1 (L.entryPoint p i) := by
  intro i j h
  have h' := congrArg (pointLabel L fun _ : P => ()) h
  have hlab : ∀ i : ℕ, (pointLabel L (fun _ : P => ()) (edgePoint L b.1 (L.entryPoint p i))).2 =
      !decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1) := by
    intro i
    have hen : EntersAt L.chord joinPoint L.start p (L.entryPoint p i) := by
      obtain ⟨n, hn⟩ := L.mem_loop_iff_iterate.1 (L.entryPoint_mem_loop p i)
      exact ⟨n, hn⟩
    have hx : (pointLabel L (fun _ : P => ()) (L.entryPoint p i)).2 = false := by
      simp only [pointLabel, isExit, eq_pointCurve (Or.inl hen), decide_eq_false_iff_not]
      exact L.isCurveFamily.not_entersAt_chord hen
    rw [edgePoint]
    by_cases k : b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1
    · simp [k, hx]
    · simp [k, pointLabel_joinPoint, hx]
  have h₂ := congrArg Prod.snd h'
  simp only [hlab, Bool.not_inj_iff, decide_eq_decide] at h₂
  refine Fin.ext (L.entryPoint_injOn p i.isLt j.isLt ?_)
  simp only [edgePoint] at h
  by_cases hi : b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1
  · rwa [if_pos hi, if_pos (h₂.1 hi)] at h
  · rw [if_neg hi, if_neg fun e => hi (h₂.2 e)] at h
    simpa only [joinPoint_joinPoint] using congrArg joinPoint h

/-- Off the first edge the link of an edge asks for equal junctions at each crossing. -/
theorem scalarOf_timeLink_of_ne {e : E} (he : e ≠ Γ.edge (L.start p).1) {g g' a : M}
    (c : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (b.1 e)) g a)
    (hc : chainJunctions c = timeJunctions L dep arr (b.1 e))
    (c' : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (Γ.flip (b.1 e))) g' a)
    (hc' : chainJunctions c' = timeJunctions L dep arr (Γ.flip (b.1 e))) :
    scalarOf (rawVec (pointLabel L fun _ => s) _ (timeJunctions L dep arr (b.1 e)) a ≫
        timeLink T L b (fun _ => s) B p e ▷ simpleObj T a ≫
          adjointHom (rawVec (pointLabel L fun _ => s) _
            (timeJunctions L dep arr (Γ.flip (b.1 e))) a)) =
      L.edgeLink T B b p s dep arr e * L.edgeBend T b p s dep arr e := by
  obtain ⟨h, ht⟩ := timeLink_of_ne (T := T) (L := L) (b := b) (lab := fun _ => s) (B := B)
    (p := p) he
  rw [ht, scalarOf_rawVec_eqToHom h c c' hc hc', PlaquetteCurves.edgeLink, if_neg he,
    PlaquetteCurves.edgeBend, ← Finset.prod_mul_distrib]
  have hne : ∀ d : D, Γ.edge d = e → ¬Γ.flip (L.start p).1 = d ∧ ¬(L.start p).1 = d :=
    fun d hd => ⟨fun k => he (by rw [← hd, ← k, Γ.edge_flip_apply]),
      fun k => he (by rw [← hd, k])⟩
  have h₀ : ∀ i : Fin (L.visitCount p), Γ.edge (L.entryPoint p i).1 = e → (i : ℕ) ≠ 0 :=
    fun i hi k => he (by rw [← hi, k, L.entryPoint_zero])
  by_cases hall : ∀ i : Fin (L.visitCount p), Γ.edge (L.entryPoint p i).1 = e →
      dep i = arr (L.prevVisit p i)
  · rw [if_pos, Finset.prod_eq_one]
    · intro i hi
      have hi := (Finset.mem_filter.1 hi).2
      rw [if_pos (hall i hi), one_mul, PlaquetteCurves.crossRatio, PlaquetteCurves.joinedVisit,
        if_neg (h₀ i hi), ← hall i hi, div_self (bendRatio_ne_zero _ _)]
    · rw [timeJunctions_eq, timeJunctions_eq, Γ.edge_flip_apply, b.2.1,
        if_neg (hne _ (b.2.1 e)).1, if_neg (hne _ (b.2.1 e)).2,
        if_neg (hne _ ((Γ.edge_flip_apply _).trans (b.2.1 e))).1,
        if_neg (hne _ ((Γ.edge_flip_apply _).trans (b.2.1 e))).2]
      refine congrArg (_ ++ ·) (congrArg (· ++ _) (List.map_congr_left fun i hi => ?_))
      simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hi
      split_ifs <;> simp [hall i hi.2.2]
  · obtain ⟨i, hi⟩ := not_forall.1 hall
    obtain ⟨hi, hne'⟩ := Classical.not_imp.1 hi
    rw [if_neg, Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      (by rw [if_neg hne', zero_mul])]
    intro hJ
    rw [timeJunctions_eq, timeJunctions_eq, Γ.edge_flip_apply, b.2.1,
      if_neg (hne _ (b.2.1 e)).1, if_neg (hne _ (b.2.1 e)).2,
      if_neg (hne _ ((Γ.edge_flip_apply _).trans (b.2.1 e))).1,
      if_neg (hne _ ((Γ.edge_flip_apply _).trans (b.2.1 e))).2] at hJ
    simp only [List.nil_append, List.append_nil] at hJ
    have := List.map_inj_left.1 hJ i (by simp [hi, h₀ i hi])
    rcases (Γ.edge_eq_iff (b.1 e) _).1 ((b.2.1 e).trans hi.symm) with k | k
    · rw [if_pos k, if_neg fun k' => Γ.flip_ne _ (k'.symm.trans k)] at this
      exact hne' this
    · rw [if_neg fun k' => Γ.flip_ne _ (k.symm.trans k'), if_pos k] at this
      exact hne' this.symm

/-- On the first edge the link is the product of the passages. -/
theorem scalarOf_timeLink_start {g g' a : M}
    (c : Chain T (pointLabel L fun _ => s)
      (timeWord L b.1 p (b.1 (Γ.edge (L.start p).1))) g a)
    (hc : chainJunctions c = timeJunctions L dep arr (b.1 (Γ.edge (L.start p).1)))
    (c' : Chain T (pointLabel L fun _ => s)
      (timeWord L b.1 p (Γ.flip (b.1 (Γ.edge (L.start p).1)))) g' a)
    (hc' : chainJunctions c' = timeJunctions L dep arr (Γ.flip (b.1 (Γ.edge (L.start p).1)))) :
    scalarOf (rawVec (pointLabel L fun _ => s) _
          (timeJunctions L dep arr (b.1 (Γ.edge (L.start p).1))) a ≫
        timeLink T L b (fun _ => s) B p (Γ.edge (L.start p).1) ▷ simpleObj T a ≫
          adjointHom (rawVec (pointLabel L fun _ => s) _
            (timeJunctions L dep arr (Γ.flip (b.1 (Γ.edge (L.start p).1)))) a)) =
      L.edgeLink T B b p s dep arr (Γ.edge (L.start p).1) *
        L.edgeBend T b p s dep arr (Γ.edge (L.start p).1) := by
  let _ := B.braidedCategory
  rw [L.edgeBend_start T b p s dep arr, L.edgeLink_mul_bendRatio]
  have hx : pointLabel L (fun _ => s) (edgePoint L b.1 (L.start p)) = L.visitPoint b p s 0 :=
    L.pointLabel_edgePoint_entryPoint b p s 0
  have hpt : ∀ i : Fin (L.visitCount p), pointLabel L (fun _ => s)
      (edgePoint L b.1 (L.entryPoint p i)) = L.visitPoint b p s i :=
    fun i => L.pointLabel_edgePoint_entryPoint b p s i
  have hedge : ∀ i ∈ L.crossVisits p, Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 :=
    fun i hi => by simp_all [PlaquetteCurves.crossVisits]
  have hhigh : ∀ i : Fin (L.visitCount p),
      L.isHigher b (edgePoint L b.1 (L.start p)) (edgePoint L b.1 (L.entryPoint p i)) =
        L.isHigher b (L.start p) (L.entryPoint p i) :=
    fun i => isHigher_edgePoint L b (L.start_mid p) (L.entryPoint_side p i)
  -- the junctions of the passages at a dart of the edge
  have hJ : ∀ d : D, Γ.edge d = Γ.edge (L.start p).1 → timeJunctions L dep arr d =
      (if Γ.flip (L.start p).1 = d then [arr (L.lastVisit p)] else []) ++
        (((L.crossVisits p).map fun i : Fin (L.visitCount p) =>
          if (L.entryPoint p i).1 = d then dep i else arr (L.prevVisit p i)) ++
          if (L.start p).1 = d then [dep (L.firstVisit p)] else []) := fun d hd => by
    rw [timeJunctions_eq, hd]
    rfl
  have hmem : ∀ {d : D}, Γ.edge d = Γ.edge (L.start p).1 → ∀ {g : M}
      (c : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p d) g a),
      chainJunctions c = timeJunctions L dep arr d →
      (Γ.flip (L.start p).1 = d → (arr (L.lastVisit p)).1 = s) ∧
        ((L.start p).1 = d → (dep (L.firstVisit p)).1 = s) := by
    intro d hd g c hc
    constructor <;> intro k
    · obtain ⟨_, -, e⟩ := fst_mem_chainJunctions c (arr (L.lastVisit p))
        (by rw [hc, hJ _ hd, if_pos k]; simp)
      exact e
    · obtain ⟨_, -, e⟩ := fst_mem_chainJunctions c (dep (L.firstVisit p))
        (by rw [hc, hJ _ hd, if_pos k]; simp)
      exact e
  have hdown : ∀ i ∈ L.crossVisits p, ((L.visitPoint b p s i).2 = false ↔
      (L.entryPoint p i).1 = b.1 (Γ.edge (L.start p).1)) := fun i hi => by
    simp only [PlaquetteCurves.visitPoint, hedge i hi, Bool.not_eq_false', decide_eq_true_eq]
    exact eq_comm
  have hflip : ∀ i ∈ L.crossVisits p,
      ((L.entryPoint p i).1 = Γ.flip (b.1 (Γ.edge (L.start p).1)) ↔
        ¬(L.entryPoint p i).1 = b.1 (Γ.edge (L.start p).1)) := fun i hi => by
    rcases (Γ.edge_eq_iff (b.1 (Γ.edge (L.start p).1)) _).1
      ((b.2.1 _).trans (hedge i hi).symm) with k | k <;>
        simp [k, Γ.flip_ne, (Γ.flip_ne _).symm]
  have hJt := hJ (b.1 (Γ.edge (L.start p).1)) (b.2.1 _)
  have hJh := hJ (Γ.flip (b.1 (Γ.edge (L.start p).1))) ((Γ.edge_flip_apply _).trans (b.2.1 _))
  by_cases ho : b.1 (Γ.edge (L.start p).1) = (L.start p).1
  · obtain ⟨h, h', ht⟩ := timeLink_of_head (T := T) (L := L) (b := b) (lab := fun _ => s)
      (B := B) (p := p) ho
    rw [if_pos ⟨(hmem (b.2.1 _) c hc).2 ho.symm,
      (hmem ((Γ.edge_flip_apply _).trans (b.2.1 _)) c' hc').1 (by rw [ho])⟩, ht]
    rw [if_neg (show ¬Γ.flip (L.start p).1 = b.1 _ from fun k => Γ.flip_ne _ (k.trans ho)),
      if_pos ho.symm, List.nil_append] at hJt
    rw [if_pos (congrArg Γ.flip ho.symm), if_neg (show ¬(L.start p).1 = Γ.flip (b.1 _) from
      fun k => Γ.flip_ne _ ((congrArg Γ.flip ho.symm).trans k.symm)), List.append_nil,
      List.singleton_append] at hJh
    have hx2 : (L.visitPoint b p s 0).2 = false := by
      simp [PlaquetteCurves.visitPoint, L.entryPoint_zero, ho]
    have key := prod_passStep_eq_rawVec_map (B := B) (pt := pointLabel L fun _ => s)
      (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ edgePoint_entryPoint_injective
      _ _ (L.crossVisits p) (fun i _ => rfl) (L.crossWord_eq_map b p) h h'
      c' (hc'.trans hJh) c (hc.trans hJt)
    simp only [hx, hpt, hhigh] at key
    rw [List.map_congr_left (g := fun i : Fin (L.visitCount p) => passStep B (L.visitPoint b p s 0)
      (L.visitPoint b p s i) (L.isHigher b (L.start p) (L.entryPoint p i))
      (if (L.entryPoint p i).1 = Γ.flip (b.1 (Γ.edge (L.start p).1)) then dep i
        else arr (L.prevVisit p i))
      (if (L.entryPoint p i).1 = b.1 (Γ.edge (L.start p).1) then dep i
        else arr (L.prevVisit p i))) fun i hi => ?_, key, ← hJh, ← hJt]
    · simp only [orientHom, hx2, cond_false, starRingEnd_apply, ← scalarOf_adjointHom,
        adjointHom_comp, adjointHom_whiskerRight, adjointHom_adjointHom, Category.assoc]
    · simp only [hx2, hflip i hi, ← hdown i hi]
      cases (L.visitPoint b p s i).2 <;> simp
  · have hfl := b.2.dir_edge_eq_flip ho
    obtain ⟨h, h', ht⟩ := timeLink_of_tail (T := T) (L := L) (b := b) (lab := fun _ => s)
      (B := B) (p := p) hfl
    rw [if_pos ⟨(hmem ((Γ.edge_flip_apply _).trans (b.2.1 _)) c' hc').2
      (by rw [hfl, Γ.flip_flip]), (hmem (b.2.1 _) c hc).1 hfl.symm⟩, ht]
    rw [if_pos hfl.symm, if_neg (show ¬(L.start p).1 = b.1 _ from fun k => ho k.symm),
      List.append_nil, List.singleton_append] at hJt
    rw [if_neg (show ¬Γ.flip (L.start p).1 = Γ.flip (b.1 _) from
        fun k => ho (Γ.flip.injective k).symm),
      if_pos (show (L.start p).1 = Γ.flip (b.1 _) by rw [hfl, Γ.flip_flip]),
      List.nil_append] at hJh
    have hx2 : (L.visitPoint b p s 0).2 = true := by
      simp [PlaquetteCurves.visitPoint, L.entryPoint_zero, ho]
    have key := prod_passStep_eq_rawVec_map (B := B) (pt := pointLabel L fun _ => s)
      (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ edgePoint_entryPoint_injective
      _ _ (L.crossVisits p) (fun i _ => rfl) (L.crossWord_eq_map b p) h h'
      c (hc.trans hJt) c' (hc'.trans hJh)
    simp only [hx, hpt, hhigh] at key
    rw [List.map_congr_left (g := fun i : Fin (L.visitCount p) => passStep B (L.visitPoint b p s 0)
      (L.visitPoint b p s i) (L.isHigher b (L.start p) (L.entryPoint p i))
      (if (L.entryPoint p i).1 = b.1 (Γ.edge (L.start p).1) then dep i
        else arr (L.prevVisit p i))
      (if (L.entryPoint p i).1 = Γ.flip (b.1 (Γ.edge (L.start p).1)) then dep i
        else arr (L.prevVisit p i))) fun i hi => ?_, key, ← hJh, ← hJt]
    · simp only [orientHom, hx2, cond_true, RingHom.id_apply]
    · simp only [hx2, hflip i hi, ← hdown i hi]
      cases (L.visitPoint b p s i).2 <;> simp

/-- **The link of an edge between chains of junctions** is the weight of the junctions on it times
their bends. -/
theorem scalarOf_timeLink (e : E) {g g' a : M}
    (c : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (b.1 e)) g a)
    (hc : chainJunctions c = timeJunctions L dep arr (b.1 e))
    (c' : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (Γ.flip (b.1 e))) g' a)
    (hc' : chainJunctions c' = timeJunctions L dep arr (Γ.flip (b.1 e))) :
    scalarOf (rawVec (pointLabel L fun _ => s) _ (timeJunctions L dep arr (b.1 e)) a ≫
        timeLink T L b (fun _ => s) B p e ▷ simpleObj T a ≫
          adjointHom (rawVec (pointLabel L fun _ => s) _
            (timeJunctions L dep arr (Γ.flip (b.1 e))) a)) =
      L.edgeLink T B b p s dep arr e * L.edgeBend T b p s dep arr e := by
  by_cases he : e = Γ.edge (L.start p).1
  · subst he
    exact scalarOf_timeLink_start c hc c' hc'
  · exact scalarOf_timeLink_of_ne he c hc c' hc'

end Edge

end LatticeConjectures.Modular
