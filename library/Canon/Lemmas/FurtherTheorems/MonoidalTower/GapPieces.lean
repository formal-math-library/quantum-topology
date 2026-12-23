import Canon.Lemmas.FurtherTheorems.MonoidalTower.MovedBordisms
import Canon.Lemmas.Tangle.Higher.Squash
import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.HigherCat.Duals
import Canon.Bordism.Higher.Gamma

/-!
# The pieces of bordisms between empty intervals

Bordisms cut along `d + k + 1` directions that are empty over their intervals in the first `k + 1`
lie, in the first direction, in the gaps between the intervals. Their pieces there are disjoint
bordisms cut along the other directions, once the first direction has become a coordinate of `ℝ^∞`.
So they form a tuple, indexed by the gaps: the bordisms are cells of a delooping.

## Main definitions

* `FurtherTheorems.MonoidalTower.emptyGamma n d k`: the `Γ`-object of tuples of disjoint bordisms that
  lie over no interval in the first `k` directions.
* `FurtherTheorems.MonoidalTower.gapMap n d k`: its map to the delooping of the one with a direction
  less.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherBord HigherBord.PBordGamma FurtherTheory
open HigherTangle Function
open scoped ContDiff

namespace FurtherTheorems.MonoidalTower

variable {n d k l m : ℕ}

/-- The value of a pointed map at a point other than the base point. -/
theorem ofGamma_map_eq_some_iff {a a' : ℕ} (f : @Quiver.Hom SegalGamma _ a a') (g : Fin a)
    (g' : Fin a') :
    InfinityCat.FinPtd.ofGamma.{0}.map f g = some g' ↔ f.hom.toFun g.succ = g'.succ := by
  change (if h : f.hom.toFun g.succ = 0 then none else some ((f.hom.toFun g.succ).pred h)) = _ ↔ _
  split_ifs with h0
  · rw [h0]
    exact ⟨fun h => by simp at h, fun h => absurd h.symm (Fin.succ_ne_zero g')⟩
  · rw [Option.some_inj]
    exact Fin.pred_eq_iff_eq_succ h0

/-- The pairs that a smash product of pointed maps sends to a given pair. -/
theorem smash_map_succ_iff {a a' m m' : ℕ} (f : @Quiver.Hom SegalGamma _ a a')
    (h : @Quiver.Hom SegalGamma _ m m') (γ : Fin (a * m)) (γ' : Fin (a' * m')) :
    (SegalGamma.smash.map (Prod.mkHom f h)).hom.toFun γ.succ = γ'.succ ↔
      f.hom.toFun (finProdFinEquiv.symm γ).1.succ = (finProdFinEquiv.symm γ').1.succ ∧
        h.hom.toFun (finProdFinEquiv.symm γ).2.succ = (finProdFinEquiv.symm γ').2.succ := by
  have key : ∀ (u : Option (Fin a')) (v : Option (Fin m')),
      ((u.bind fun x => v.map fun y => finProdFinEquiv (x, y)).elim 0 Fin.succ :
        Fin (a' * m' + 1)) = γ'.succ ↔
          u = some (finProdFinEquiv.symm γ').1 ∧ v = some (finProdFinEquiv.symm γ').2 := by
    rintro (_ | x) (_ | y)
    · simp [(Fin.succ_ne_zero γ').symm]
    · simp [(Fin.succ_ne_zero γ').symm]
    · simp [(Fin.succ_ne_zero γ').symm]
    · change (finProdFinEquiv (x, y)).succ = γ'.succ ↔ _
      rw [Fin.succ_inj, Option.some_inj, Option.some_inj, ← Equiv.eq_symm_apply, Prod.ext_iff]
  exact (key _ _).trans (and_congr (ofGamma_map_eq_some_iff f _ _) (ofGamma_map_eq_some_iff h _ _))

/-- The derivative of a function that is affine along a line. -/
theorem fderiv_apply_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {x u : E} {v : F}
    (h : ∀ τ : ℝ, f (x + τ • u) = f x + τ • v) : fderiv ℝ f x u = v := by
  refine ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt u).unique ?_
  have h1 : HasDerivAt (fun τ : ℝ => f x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (f x)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall h)

/-- The derivative of the squashing vanishes nowhere. -/
theorem deriv_squash_ne_zero (u : ℝ) : deriv squash u ≠ 0 := by
  intro h0
  have hd : HasDerivAt squash 0 u := h0 ▸ (contDiff_squash.differentiable (by simp) u).hasDerivAt
  have hU : {w : ℝ | w ^ 2 < 1} ∈ nhds (squash u) :=
    (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (squash_sq_lt_one u)
  have h1 := ((contDiffOn_unsquash.contDiffAt hU).differentiableAt (by simp)).hasDerivAt.comp u hd
  rw [show unsquash ∘ squash = id from funext unsquash_squash, mul_zero] at h1
  exact one_ne_zero ((hasDerivAt_id u).unique h1)

/-- Different numbers are squashed to different ones. -/
theorem squash_injective : Injective squash :=
  LeftInverse.injective unsquash_squash

/-- The squashed first coordinate. -/
noncomputable def squashFirst (y : (Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ := squash (y.1 0)

/-- The squashed first coordinate is smooth. -/
theorem contDiff_squashFirst : ContDiff ℝ ∞ (squashFirst (d := d) (l := l)) :=
  contDiff_squash.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)

/-- The squashed first coordinate is bounded. -/
theorem abs_squashFirst_le (y : (Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ)) : |squashFirst y| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by
    have := squash_sq_lt_one (y.1 0)
    rw [squashFirst]
    nlinarith)

/-- The squashed first coordinate changes to first order when the first coordinate does. -/
theorem fderiv_squashFirst (y : (Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ)) (u : Fin (d + 1) → ℝ)
    (h : fderiv ℝ squashFirst y (u, 0) = 0) : u 0 = 0 := by
  have h1 : HasFDerivAt (squashFirst (d := d) (l := l)) _ y :=
    (contDiff_squash.differentiable (by simp) (y.1 0)).hasDerivAt.comp_hasFDerivAt y
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin (d + 1) → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
  rw [h1.fderiv] at h
  exact (mul_eq_zero.1 h).resolve_left (deriv_squash_ne_zero _)

/-- The points that lie in the gap `c` in the first direction. -/
def gapPart {a : ℕ} (I : IntSimplex a l) (c : Fin a) : Set (TotalInf (d + 1) l) :=
  {x | I.InGap c x.2.2 (x.2.1 0)}

/-- The first direction becomes a coordinate of `ℝ^∞`, squashed into an interval. -/
noncomputable def gapPoint : TotalInf (d + 1) l → TotalInf d l :=
  move (fun _ => 1) squashFirst fun y => Fin.tail y.1

/-- The point whose first direction has become a coordinate of `ℝ^∞`. -/
theorem gapPoint_apply (x : TotalInf (d + 1) l) :
    gapPoint x = (shiftInf (squash (x.2.1 0)) x.1, Fin.tail x.2.1, x.2.2) :=
  Prod.ext ((congrArg (fun t => shiftPath t _ _) (ExtSimplex.stepTime_one _)).trans
    (shiftPath_one _ _)) rfl

/-- No information is lost when the first direction becomes a coordinate of `ℝ^∞`. -/
theorem gapPoint_injective : Injective (gapPoint (d := d) (l := l)) := by
  intro x y h
  rw [gapPoint_apply, gapPoint_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : squash (x.2.1 0) = squash (y.2.1 0) := congrFun h1 0
  refine Prod.ext (funext fun a => congrFun h1 (a + 1)) (Prod.ext (funext fun i => ?_) h3)
  induction i using Fin.cases with
  | zero => exact squash_injective h0
  | succ i => exact congrFun h2 i

/-- The part of a bordism in one gap of the first direction is a bordism. -/
theorem IsBordism.inter_gapPart {K : Fin (d + 1) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf (d + 1) l)} (h : IsBordism n I M) (hM : ∀ x ∈ M, ∀ j,
      ¬((I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (I 0).b j x.2.2)) (c : Fin (K 0)) :
    IsBordism n I (M ∩ gapPart (I 0) c) := by
  have hcont : Continuous fun q : (Fin (d + 1) → ℝ) × ExtSimplex l => q.1 0 :=
    (continuous_apply 0).comp continuous_fst
  refine h.inter (U := {q | (I 0).InGap c q.2 (q.1 0)})
    (Z := {q | (I 0).b c.castSucc q.2 ≤ q.1 0 ∧ q.1 0 ≤ (I 0).a c.succ q.2})
    ((isOpen_lt (((I 0).continuous_b _).comp continuous_snd) hcont).inter
      (isOpen_lt hcont (((I 0).continuous_a _).comp continuous_snd)))
    ((isClosed_le (((I 0).continuous_b _).comp continuous_snd) hcont).inter
      (isClosed_le hcont (((I 0).continuous_a _).comp continuous_snd)))
    fun x hx => ⟨fun hc => ⟨hc.1.le, hc.2.le⟩, fun hc => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_ne hc.1 fun e => hM x hx c.castSucc ⟨((I 0).lt _ _).le.trans e.le, e.ge⟩
  · exact lt_of_le_of_ne hc.2 fun e => hM x hx c.succ ⟨e.ge, e.le.trans ((I 0).lt _ _).le⟩

/-- The points of a bordism lie in its box. -/
theorem IsBordism.mem_boxFamily {K : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf d l)} (h : IsBordism n I M) {x : TotalInf d l} (hx : x ∈ M) :
    x.2 ∈ boxFamily I := by
  obtain ⟨r, σ, rfl, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := hx
  exact σ.subset_box y hy

/-- A point of a bordism in a direction without points over intervals lies in exactly one gap. -/
theorem IsBordism.existsUnique_inGap {K : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf (d + k) l)} (h : IsBordism n I M) (hM : AvoidsNew I M)
    {x : TotalInf (d + k) l} (hx : x ∈ M) {i : Fin (d + k)} (hi : (i : ℕ) < k) :
    ∃! c, (I i).InGap c x.2.2 (x.2.1 i) :=
  (I i).existsUnique_inGap (h.mem_boxFamily hx i).1 (h.mem_boxFamily hx i).2 (hM x hx i hi)

/-- The image of a bordism whose first direction becomes a coordinate of `ℝ^∞`. -/
theorem IsBordism.gapPoint {K : Fin (d + (k + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf (d + (k + 1)) l)} (h : IsBordism n I M) (hM : AvoidsNew (k := k + 1) I M) :
    IsBordism n (fun i : Fin (d + k) => I i.succ) (MonoidalTower.gapPoint '' M) := by
  have hQ : ContDiff ℝ ∞ fun y : (Fin (d + k + 1) → ℝ) × (Fin (l + 1) → ℝ) =>
      (Fin.tail y.1 : Fin (d + k) → ℝ) :=
    contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i.succ).comp contDiff_fst
  refine h.move (k' := k) (I' := fun i => I i.succ) hM (fun j => ⟨rfl, rfl⟩) (fun _ => 1)
    contDiff_squashFirst hQ (fun y j => rfl)
    (fun x hx i hi => (h.existsUnique_inGap hM hx (i := i.succ) (Nat.succ_lt_succ hi)).exists)
    ⟨1, fun x _ => abs_squashFirst_le _⟩ (fun x _ u hu hu0 => funext fun i => ?_)
    fun x _ y _ _ hQ hP => funext fun i => ?_
  · induction i using Fin.cases with
    | zero => exact fderiv_squashFirst _ u (hu0.resolve_left (by
        rw [ExtSimplex.stepTime_one]
        exact one_ne_zero))
    | succ i => exact congrFun ((fderiv_apply_of_line hQ (v := Fin.tail u)
        fun τ => rfl).symm.trans hu) i
  · induction i using Fin.cases with
    | zero => exact squash_injective (hP.resolve_left (by
        rw [ExtSimplex.stepTime_one]
        exact one_ne_zero))
    | succ i => exact congrFun hQ i

/-- The tuples of bordisms without points over their intervals in the first `k` directions. -/
def emptyTuples (n d k : ℕ) (m : SegalGamma) (K : (Fin (d + k) → SimplexCategory)ᵒᵖ) :
    (((PBordGamma n (d + k)).obj m).obj K).Subcomplex where
  obj _ := {p | ∀ β, AvoidsNew (intervals p) (total p β)}
  map f _ hp β x hx := hp β (TotalInf.map f.unop.toOrderHom x) hx

/-- The `Γ`-object of tuples of disjoint bordisms cut along `d + k` directions that lie over no
interval in the first `k`. -/
def emptyGamma (n d k : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + k) where
  obj m :=
    { obj := fun K => emptyTuples n d k m K
      map := fun {K K'} g => SSet.Subcomplex.lift
        ((emptyTuples n d k m K).ι ≫ ((PBordGamma n (d + k)).obj m).map g) (by
          rintro L _ ⟨p, rfl⟩ β x hx i hi j
          exact p.2 β x hx.1 i hi _)
      map_id := fun K => by
        ext L p
        exact Subtype.ext (congrArg (fun f => f.app L p.1)
          (((PBordGamma n (d + k)).obj m).map_id K))
      map_comp := fun g h => by
        ext L p
        exact Subtype.ext (congrArg (fun f => f.app L p.1)
          (((PBordGamma n (d + k)).obj m).map_comp g h)) }
  map {m m'} f :=
    { app := fun K => SSet.Subcomplex.lift
        ((emptyTuples n d k m K).ι ≫ ((PBordGamma n (d + k)).map f).app K) (by
          rintro L _ ⟨p, rfl⟩ β x hx i hi j
          obtain ⟨b, -, hb⟩ := Set.mem_iUnion₂.1 hx
          exact p.2 b x hb i hi j)
      naturality := fun K K' g => by
        ext L p
        exact Subtype.ext (congrArg (fun f => f.app L p.1)
          (((PBordGamma n (d + k)).map f).naturality g)) }
  map_id m := by
    ext K L p
    exact Subtype.ext (congrArg (fun f => (f.app K).app L p.1) ((PBordGamma n (d + k)).map_id m))
  map_comp f g := by
    ext K L p
    exact Subtype.ext (congrArg (fun f => (f.app K).app L p.1)
      ((PBordGamma n (d + k)).map_comp f g))

section

variable {K : (Fin (d + (k + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The entries of a tuple are bordisms. -/
theorem isBordism_total {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    IsBordism n (intervals p) (total p β) :=
  (isPBordTuple_iff.1 p.2).1 β

/-- The pieces of a tuple in the gaps of the first direction are disjoint bordisms. -/
theorem isPBordTuple_gap (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) :
    IsPBordTuple n (fun i : Fin (d + k) => intervals p.1 i.succ)
      fun γ : Fin ((K.unop 0).len * m) => gapPoint '' (total p.1 (finProdFinEquiv.symm γ).2 ∩
        gapPart (intervals p.1 0) (finProdFinEquiv.symm γ).1) := by
  refine isPBordTuple_iff.2 ⟨fun γ => ((isBordism_total p.1 _).inter_gapPart
    (fun x hx j => p.2 _ x hx 0 (Nat.succ_pos k) j) _).gapPoint fun x hx => p.2 _ x hx.1,
    fun γ γ' hne => ?_⟩
  refine (Set.disjoint_image_iff gapPoint_injective).2 (Set.disjoint_left.2 ?_)
  rintro x ⟨hx, hg⟩ ⟨hx', hg'⟩
  refine hne (finProdFinEquiv.symm.injective (Prod.ext ?_ ?_))
  · exact ((isBordism_total p.1 _).existsUnique_inGap (p.2 _) hx (i := 0)
      (Nat.succ_pos k)).unique hg hg'
  · exact not_not.1 fun h => Set.disjoint_left.1 (p.1.2.2 h) hx hx'

/-- The pieces of a tuple in the gaps of the first direction. -/
noncomputable def gapTuple (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) :
    (((delooping (emptyGamma n d k)).obj m).obj K).obj L :=
  ⟨⟨(fun i => intervals p.1 i.succ, fun γ => gapPoint '' (total p.1 (finProdFinEquiv.symm γ).2 ∩
      gapPart (intervals p.1 0) (finProdFinEquiv.symm γ).1)), isPBordTuple_gap p⟩, by
    rintro γ _ ⟨x, hx, rfl⟩ i hi j
    exact p.2 _ x hx.1 i.succ (Nat.succ_lt_succ hi) j⟩

/-- Cut down to selected intervals, the pieces of a tuple are joined to the pieces between these. -/
theorem gapPoint_image_reindex {K' : (Fin (d + (k + 1)) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) (γ' : Fin ((K'.unop 0).len * m)) :
    gapPoint '' (total p.1 (finProdFinEquiv.symm γ').2 ∩ Prod.snd ⁻¹' boxFamily
        (fun i => (intervals p.1 i).reindex (g.unop i).toOrderHom) ∩
        gapPart ((intervals p.1 0).reindex (g.unop 0).toOrderHom) (finProdFinEquiv.symm γ').1) =
      (⋃ γ : Fin ((K.unop 0).len * m), ⋃ (_ : (SegalGamma.smash.map (Prod.mkHom
        (SegalGamma.ofSimplex.map (g.unop 0).op) (@CategoryStruct.id SegalGamma _ m))).hom.toFun
          γ.succ = γ'.succ),
          gapPoint '' (total p.1 (finProdFinEquiv.symm γ).2 ∩
            gapPart (intervals p.1 0) (finProdFinEquiv.symm γ).1)) ∩
        Prod.snd ⁻¹' boxFamily
          (fun i => (intervals p.1 i.succ).reindex (g.unop i.succ).toOrderHom) := by
  have hiff : ∀ γ : Fin ((K.unop 0).len * m), (SegalGamma.smash.map (Prod.mkHom
      (SegalGamma.ofSimplex.map (g.unop 0).op) (@CategoryStruct.id SegalGamma _ m))).hom.toFun
        γ.succ = γ'.succ ↔
      cutIndex (g.unop 0).toOrderHom (finProdFinEquiv.symm γ).1.succ =
        (finProdFinEquiv.symm γ').1.succ ∧
          (finProdFinEquiv.symm γ).2 = (finProdFinEquiv.symm γ').2 := fun γ =>
    (smash_map_succ_iff (SegalGamma.ofSimplex.map (g.unop 0).op) (@CategoryStruct.id SegalGamma _ m)
      γ γ').trans (and_congr_right' Fin.succ_inj)
  ext y
  constructor
  · rintro ⟨x, ⟨⟨hx, hb⟩, hc⟩, rfl⟩
    obtain ⟨c, hxc, -⟩ := (isBordism_total p.1 _).existsUnique_inGap (p.2 _) hx (i := 0)
      (Nat.succ_pos k)
    refine ⟨Set.mem_iUnion₂.2 ⟨finProdFinEquiv (c, (finProdFinEquiv.symm γ').2), ?_, x, ?_, rfl⟩,
      fun i => ?_⟩
    · refine (hiff _).2 ?_
      rw [Equiv.symm_apply_apply]
      exact ⟨((intervals p.1 0).inGap_reindex_iff _ hxc _).1 hc, rfl⟩
    · rw [Equiv.symm_apply_apply]
      exact ⟨hx, hxc⟩
    · rw [gapPoint_apply]
      exact hb i.succ
  · rintro ⟨hy, hb⟩
    obtain ⟨γ, hγ, x, ⟨hx, hxc⟩, rfl⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨hc, hβ⟩ := (hiff γ).1 hγ
    have hg := ((intervals p.1 0).inGap_reindex_iff _ hxc _).2 hc
    refine ⟨x, ⟨⟨hβ ▸ hx, fun i => ?_⟩, hg⟩, rfl⟩
    rw [gapPoint_apply] at hb
    induction i using Fin.cases with
    | zero => exact inGap_mem_box hg
    | succ i => exact hb i

/-- The pieces of unions of entries are the unions of the pieces. -/
theorem gapPoint_image_gamma {m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) (γ' : Fin ((K.unop 0).len * m')) :
    gapPoint '' ((⋃ β : Fin m, ⋃ (_ : f.hom.toFun β.succ = (finProdFinEquiv.symm γ').2.succ),
        total p.1 β) ∩ gapPart (intervals p.1 0) (finProdFinEquiv.symm γ').1) =
      ⋃ γ : Fin ((K.unop 0).len * m), ⋃ (_ : (SegalGamma.smash.map (Prod.mkHom
        (@CategoryStruct.id SegalGamma _ (K.unop 0).len) f)).hom.toFun γ.succ = γ'.succ),
          gapPoint '' (total p.1 (finProdFinEquiv.symm γ).2 ∩
            gapPart (intervals p.1 0) (finProdFinEquiv.symm γ).1) := by
  have hiff : ∀ γ : Fin ((K.unop 0).len * m), (SegalGamma.smash.map (Prod.mkHom
      (@CategoryStruct.id SegalGamma _ (K.unop 0).len) f)).hom.toFun γ.succ = γ'.succ ↔
      (finProdFinEquiv.symm γ).1 = (finProdFinEquiv.symm γ').1 ∧
        f.hom.toFun (finProdFinEquiv.symm γ).2.succ = (finProdFinEquiv.symm γ').2.succ := fun γ =>
    (smash_map_succ_iff (@CategoryStruct.id SegalGamma _ (K.unop 0).len) f γ γ').trans
      (and_congr_left' Fin.succ_inj)
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    obtain ⟨β, hβ, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨finProdFinEquiv ((finProdFinEquiv.symm γ').1, β), ?_, x, ?_, rfl⟩
    · refine (hiff _).2 ?_
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, hβ⟩
    · rw [Equiv.symm_apply_apply]
      exact ⟨hx, hc⟩
  · intro hy
    obtain ⟨γ, hγ, x, ⟨hx, hxc⟩, rfl⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨hc, hβ⟩ := (hiff γ).1 hγ
    exact ⟨x, ⟨Set.mem_iUnion₂.2 ⟨_, hβ, hx⟩, hc ▸ hxc⟩, rfl⟩

end

/-- The bordisms cut along `k + 1` new directions as tuples cut along `k` new directions: the pieces
between the intervals of the first direction. -/
noncomputable def gapMap (n d k : ℕ) : emptyGamma n d (k + 1) ⟶ delooping (emptyGamma n d k) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom gapTuple
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ => ?_)))
            refine image_preimage_map f.unop.toOrderHom (F := gapPoint) (G := gapPoint)
              (fun y => ?_) (fun _ => rfl) (fun _ => rfl)
              (total p.1 (finProdFinEquiv.symm γ).2 ∩
                gapPart (intervals p.1 0) (finProdFinEquiv.symm γ).1)
            rw [gapPoint_apply, gapPoint_apply]
            rfl }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext (gapPoint_image_reindex g p)))) }
  naturality m m' f := by
    ext K L p : 6
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext (gapPoint_image_gamma f p))))

end FurtherTheorems.MonoidalTower
