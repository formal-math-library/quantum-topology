/-
The actions of loops on the complexes of a multi-diagram and the maps of triangles.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.LoopPotential
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.LoopProducts
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.BlockMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.DiscInputs

/-!
# Loops and triangle maps

Finitely many points off the circles weigh each disc by the sum of its multiplicities there.  For
the points beside the crossings of a loop with one family of circles this is the action of the loop
on the Floer complex.  It is a chain map, commutes up to homotopy with the triangle maps of changes
of the other circles, and is null homotopic when periodic domains have an even sum at the points
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 4.2.5).

## Main definitions

* `FurtherProofs.FloerNaturality.loopMap`: the action on the chains of a set of generators.
* `FurtherProofs.FloerNaturality.PairOff`: the points have no weight on a pair of families.

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.isEquivariantChainMap_loopMap`: the chain map.
* `FurtherProofs.FloerNaturality.IsUpperMap.comp_loopMap`,
  `FurtherProofs.FloerNaturality.IsLowerMap.comp_loopMap`: it commutes with triangle maps.
* `FurtherProofs.FloerNaturality.IsDiscSetting.loopMap_null`: it is null homotopic.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (HasFlavour discs triangles rightProduct
  leftProduct)
open FurtherTheory.RibbonMaps (loopDiscs loopTriangles diagonal)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff convolve RespectsBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {a b i j l : Fin N} {ι : Type*} [Fintype ι]

/-- The discs of index one, weighted by the sum of their multiplicities at finitely many points, on
the chains of a set of generators. -/
abbrev loopMap (m : Fin D.k) (f : Flavour) (S : Set (D.Generator a b)) (q : ι → D.Surface)
    (P : D.PathOn) : Module.End (ZMod 2) (S × f.levels →₀ ZMod 2) :=
  levelMap (restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S) f.levels

variable {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))]

section Discs

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A weighted count that is not zero has a disc of its multiplicity. -/
theorem exists_disc_of_loopDiscs_ne_zero {q : ι → D.Surface} {P : D.PathOn} {x y : D.Generator a b}
    {n : ℤ} (h : loopDiscs (D.curve a) (D.curve b) (D.w m) q P x y n ≠ 0) :
    ∃ t : Degeneration.Disc (D.curve a) (D.curve b) P x y,
      IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) t.1.1 n := by
  by_contra hc
  have : IsEmpty (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P x y n) :=
    ⟨fun t => hc ⟨t.1, t.2⟩⟩
  exact h (Finset.sum_eq_zero fun i _ => finsum_of_isEmpty _)

variable {hab : a ≠ b} {S : Set (D.Generator a b)} {P : D.PathOn} {q : ι → D.Surface}
  (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1) (hP : Δ.IsRegularPath 3 a b hab P)

include h

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The weighted discs respect sets of generators that are closed under classes. -/
theorem IsDiscSetting.respectsBlock_loopDiscs :
    RespectsBlock (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S := fun x y _ hne =>
  have ⟨t, _⟩ := exists_disc_of_loopDiscs_ne_zero hne
  h.closed x y ⟨t.1.1⟩

include hk hP

/-- The weighted discs act in the flavour. -/
theorem IsDiscSetting.hasFlavour_loopDiscs :
    HasFlavour f (restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S) where
  neg x y n hn := FurtherTheory.RibbonMaps.loopDiscs_of_neg
    (Δ.disc_nonneg_basepoint m hab hP.path x.1 y.1) hn
  finite hm x y := by
    have := (Δ.pairData a b hab).finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk
      (h.strong hm) hP.path hP.isMinusRegular x.2 y.2
    exact (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Degeneration.Disc (D.curve a) (D.curve b) P x.1 y.1 => t.1.1)
      ((D.pair a b hab).w_notMem m)).subset fun n hn => exists_disc_of_loopDiscs_ne_zero hn

variable (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
include hq

/-- The weighted discs commute with the discs. -/
theorem IsDiscSetting.convolve_loopDiscs :
    convolve (restrictCoeff (discs m P) S S)
        (restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S) =
      convolve (restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S)
        (restrictCoeff (discs m P) S S) := by
  have := (D.pair a b hab).finite_generator
  exact funext₃ fun x v n => (CharTwo.add_eq_zero.1 (FurtherTheory.RibbonMaps.convolve_loopDiscs
    (h.inputs hk hP) (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) (D.transverse a b hab)
    (fun c => FloerTheory.mem_offCurves_of_notMem (D.notMem_circle (hq c) a)
      (D.notMem_circle (hq c) b)) x v n)).symm

/-- **The action of a loop is a chain map.** -/
theorem IsDiscSetting.isEquivariantChainMap_loopMap :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P)
      (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P) (loopMap m f S q P) := by
  have := (D.pair a b hab).finite_generator
  have hd := h.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hP
  exact isEquivariantChainMap_levelMap hd hd (h.hasFlavour_loopDiscs hk hP)
    (h.convolve_loopDiscs hk hP hq)

/-- **The action of a loop is null homotopic** when every periodic domain has an even sum at the
points. -/
theorem IsDiscSetting.loopMap_null (hcard : Even (Fintype.card ι))
    (heven : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (D.curve a))
      (Manifold3.circleSet (D.curve b)) (range D.w) g → Even (∑ c, g (q c))) :
    AreHomotopicAt m P P (loopMap m f S q P) 0 := by
  have := (D.pair a b hab).finite_generator
  have : Subsingleton (Fin (D.pair a b hab).k) := by
    rw [show (D.pair a b hab).k = 1 from hk]
    infer_instance
  have hd := h.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hP
  have hl := h.hasFlavour_loopDiscs (m := m) (q := q) hk hP
  obtain ⟨g, hg⟩ := FurtherTheory.RibbonMaps.exists_loopDiscs_eq (D.pair a b hab) m hcard
    (fun c => FloerTheory.mem_offCurves_of_notMem (D.notMem_circle (hq c) a)
      (D.notMem_circle (hq c) b)) heven (h.inputs hk hP)
  have h0 : levelMap (0 : S → S → ℤ → ZMod 2) f.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelMap]
  rw [← h0]
  refine AreHomotopicCoefficients.areEquivariantlyHomotopic hd hd ⟨diagonal g, ?_, fun x v n => ?_⟩
    hl ⟨fun _ _ _ _ => rfl, fun _ _ _ => by simp⟩ (h.convolve_loopDiscs hk hP hq) ?_
  · refine ⟨fun x v n hn => if_neg fun e => hn.ne e.2, fun _ x v =>
      (finite_singleton 0).subset fun n hn => ?_⟩
    by_contra hne
    exact hn (if_neg fun e => hne e.2)
  · have e : restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S x v n =
        convolve (diagonal g) (restrictCoeff (discs m P) S S) x v n +
          convolve (restrictCoeff (discs m P) S S) (diagonal g) x v n := hg x v n
    rw [e, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, add_assoc,
      add_comm (convolve (restrictCoeff (discs m P) S S) (diagonal g) x v n)]
    exact CharTwo.add_self_eq_zero _
  · funext x v n
    simp [convolve]

end Discs

section Triangles

variable (D) in
/-- The points pair off in the regions of two families of circles. -/
def PairOff (a b : Fin N) (q : ι → D.Surface) : Prop :=
  ∃ σ : ι → ι, Function.Involutive σ ∧ (∀ c, σ c ≠ c) ∧ ∀ c, q (σ c) ∈
    connectedComponentIn (offCurves (range ∘ D.curve a) (range ∘ D.curve b)) (q c)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Points that pair off have no weight. -/
theorem PairOff.loopDiscs_eq_zero {q : ι → D.Surface} (h : PairOff D a b q) (P : D.PathOn)
    (x y : D.Generator a b) (n : ℤ) : loopDiscs (D.curve a) (D.curve b) (D.w m) q P x y n = 0 := by
  obtain ⟨σ, hσ, hne, hq⟩ := h
  exact FurtherTheory.RibbonMaps.loopDiscs_eq_zero
    (fun k => (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed)
    (fun k => (isCompact_range ((D.isCurveFamily_curve b).continuous k)).isClosed) hσ hne hq x y n

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A periodic domain has an even sum at points that pair off. -/
theorem PairOff.even_sum {q : ι → D.Surface} (h : PairOff D a b q) {W : Set D.Surface}
    {g : D.Surface → ℤ} (hg : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (D.curve a))
      (Manifold3.circleSet (D.curve b)) W g) : Even (∑ c, g (q c)) := by
  obtain ⟨σ, hσ, hne, hq⟩ := h
  have e : offCurves (range ∘ D.curve a) (range ∘ D.curve b) =
      univ \ (Manifold3.circleSet (D.curve a) ∪ Manifold3.circleSet (D.curve b)) :=
    compl_eq_univ_sdiff _
  have heq : ∀ c, g (q (σ c)) = g (q c) := fun c =>
    hg.1 _ (e ▸ connectedComponentIn_nonempty_iff.1 ⟨_, hq c⟩) _ (e ▸ hq c)
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sum]
  exact Finset.sum_involution (fun c _ => σ c) (fun c _ => by rw [heq, CharTwo.add_self_eq_zero])
    (fun c _ _ => hne c) (fun c _ => Finset.mem_univ _) fun c _ => hσ c

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Two points of one region pair off. -/
theorem pairOff_pair {p p' : D.Surface} (hp : p ∈ offCurves (range ∘ D.curve a) (range ∘ D.curve b))
    (hp' : p' ∈ connectedComponentIn (offCurves (range ∘ D.curve a) (range ∘ D.curve b)) p) :
    PairOff D a b ![p, p'] :=
  ⟨Equiv.swap 0 1, Equiv.swap_apply_self 0 1, by decide, Fin.forall_fin_two.2
    ⟨hp', connectedComponentIn_eq hp' ▸ mem_connectedComponentIn hp⟩⟩

variable {q : ι → D.Surface} {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} {f₁ f₂ : Flavour}
  {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}

/-- The weighted triangles of a regular family act in the flavour. -/
theorem IsProductSetting.finite_loopTriangles (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    (hK : Δ.IsRegularFamily 3 J i j l K) (hf : (-1 : ℤ) ∈ f.levels) {x : D.Generator i j}
    (hx : x ∈ S₁) {y : D.Generator j l} (hy : y ∈ S₂) {v : D.Generator i l} (hv : v ∈ S₃) :
    {n | loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K x y v n ≠ 0}.Finite := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  refine (H.finite hf 0 x hx y hy v hv).subset fun n hn => ?_
  by_contra hc
  have : IsEmpty {t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v //
      IsTriangleMultiplicity (D.w m) t.1.1 n} := ⟨fun t => hc ⟨t.1.1.1, t.1.1.2, t.2,
    fun p hp k hk => (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2 hp hk).1⟩⟩
  exact hn (Finset.sum_eq_zero fun c _ => finsum_of_isEmpty _)

/-- The weighted triangles have no negative multiplicities. -/
theorem loopTriangles_of_neg (hK : Δ.IsRegularFamily 3 J i j l K) (x : D.Generator i j)
    (y : D.Generator j l) (v : D.Generator i l) {n : ℤ} (hn : n < 0) :
    loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K x y v n = 0 := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  refine FurtherTheory.RibbonMaps.loopTriangles_of_neg (fun t n h => ?_) hn
  exact (Δ.multiplicity_nonneg_of_triangle hfam t.2.2 (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) h).1

/-- **Products with a cycle from the right** commute with the points up to homotopy. -/
theorem IsProductSetting.rightProduct_loopDiscs (H : IsProductSetting D m f f₂ f S₁ S₂ S₃)
    (hJij : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (hJjl : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (hJil : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) (hpair : PairOff D j l q)
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hS : ∀ y ∈ θ.support, y.1 ∈ S₂)
    (hθ : ∀ y' (k : ℤ), k ≤ 0 →
      θ.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S₁ S₁)
      (restrictCoeff (discs m (J i l)) S₃ S₃)
      (restrictCoeff (convolve (loopDiscs (D.curve i) (D.curve j) (D.w m) q (J i j))
        (rightProduct m K θ)) S₁ S₃)
      (restrictCoeff (convolve (rightProduct m K θ)
        (loopDiscs (D.curve i) (D.curve l) (D.w m) q (J i l))) S₁ S₃) := by
  have := (D.pair i j H.ne.1).finite_generator
  have := (D.pair i l H.ne.2.2).finite_generator
  refine areHomotopicCoefficients_restrict
    (h := cornerSum (loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K) θ)
    (respectsBlock_discs H.ne.1 H.fst.closed m (J i j))
    (respectsBlock_discs H.ne.2.2 H.top.closed m (J i l))
    (HasFlavour.cornerSum (t := fun (x : S₁) y (v : S₃) => loopTriangles (D.curve i) (D.curve j)
      (D.curve l) (D.w m) q K x.1 y v.1) θ (fun x y v n hn => loopTriangles_of_neg hK x.1 y v.1 hn)
      fun hf x v y hy => H.finite_loopTriangles hK hf x.2 (hS y hy) v.2) fun x hx v hv n => ?_
  exact FurtherTheory.RibbonMaps.convolve_rightProduct_loopDiscs Δ H.ne.1 H.ne.2.1 H.ne.2.2
    (by norm_num) ENNReal.ofNat_ne_top hJij hJjl hJil hK H.one m hq θ hθ
    (fun y _ y' n => hpair.loopDiscs_eq_zero _ _ _ _)
    (fun y hy => FurtherTheory.TriangleLevels.levelEndsAt_of_antichain Δ H.ne.1 H.ne.2.1 H.ne.2.2
      (by norm_num) ENNReal.ofNat_ne_top hJij hJjl hJil hK H.one m H.fst.antichain H.fst.closed
      H.snd.antichain H.snd.closed H.top.antichain H.top.closed H.triangles hx (hS y hy) hv) n

/-- **Products with a cycle from the left** commute with the points up to homotopy. -/
theorem IsProductSetting.leftProduct_loopDiscs (H : IsProductSetting D m f₁ f f S₁ S₂ S₃)
    (hJij : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (hJjl : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (hJil : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) (hpair : PairOff D i j q)
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hS : ∀ x ∈ θ.support, x.1 ∈ S₁)
    (hθ : ∀ x' (k : ℤ), k ≤ 0 →
      θ.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) S₂ S₂)
      (restrictCoeff (discs m (J i l)) S₃ S₃)
      (restrictCoeff (convolve (loopDiscs (D.curve j) (D.curve l) (D.w m) q (J j l))
        (leftProduct m K θ)) S₂ S₃)
      (restrictCoeff (convolve (leftProduct m K θ)
        (loopDiscs (D.curve i) (D.curve l) (D.w m) q (J i l))) S₂ S₃) := by
  have := (D.pair j l H.ne.2.1).finite_generator
  have := (D.pair i l H.ne.2.2).finite_generator
  refine areHomotopicCoefficients_restrict (h := cornerSum (fun y x v =>
      loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K x y v) θ)
    (respectsBlock_discs H.ne.2.1 H.snd.closed m (J j l))
    (respectsBlock_discs H.ne.2.2 H.top.closed m (J i l))
    (HasFlavour.cornerSum (t := fun (y : S₂) x (v : S₃) => loopTriangles (D.curve i) (D.curve j)
      (D.curve l) (D.w m) q K x y.1 v.1) θ (fun y x v n hn => loopTriangles_of_neg hK x y.1 v.1 hn)
      fun hf y v x hx => H.finite_loopTriangles hK hf (hS x hx) y.2 v.2) fun y hy v hv n => ?_
  exact FurtherTheory.RibbonMaps.convolve_leftProduct_loopDiscs Δ H.ne.1 H.ne.2.1 H.ne.2.2
    (by norm_num) ENNReal.ofNat_ne_top hJij hJjl hJil hK H.one m hq θ hθ
    (fun x _ x' n => hpair.loopDiscs_eq_zero _ _ _ _)
    (fun x hx => FurtherTheory.TriangleLevels.levelEndsAt_of_antichain Δ H.ne.1 H.ne.2.1 H.ne.2.2
      (by norm_num) ENNReal.ofNat_ne_top hJij hJjl hJil hK H.one m H.fst.antichain H.fst.closed
      H.snd.antichain H.snd.closed H.top.antichain H.top.closed H.triangles (hS x hx) hy hv) n

end Triangles

section Maps

variable {q : ι → D.Surface} (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) {P P' Q R : D.PathOn}
include hq

/-- Coefficients of a chain map that commute up to homotopy with the weighted discs. -/
theorem areHomotopicAt_loopMap {hab : a ≠ b} {hij : i ≠ j} {S : Set (D.Generator a b)}
    {S' : Set (D.Generator i j)} (h : IsDiscSetting (D.pair a b hab) f S)
    (h' : IsDiscSetting (D.pair i j hij) f S') (hk : D.k = 1) (hP : Δ.IsRegularPath 3 a b hab P)
    (hP' : Δ.IsRegularPath 3 i j hij P') {F : D.Generator a b → D.Generator i j → ℤ → ZMod 2}
    (hF : HasFlavour f (restrictCoeff F S S'))
    (hc : IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P)
      (lowerLevel (ZMod 2) S' f.levels) (pathDifferential m f S' P')
      (levelMap (restrictCoeff F S S') f.levels))
    (e : AreHomotopicCoefficients f (restrictCoeff (discs m P) S S)
      (restrictCoeff (discs m P') S' S')
      (restrictCoeff (convolve (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) F) S S')
      (restrictCoeff (convolve F (loopDiscs (D.curve i) (D.curve j) (D.w m) q P')) S S')) :
    AreHomotopicAt m P P' (loopMap m f S' q P' ∘ₗ levelMap (restrictCoeff F S S') f.levels)
      (levelMap (restrictCoeff F S S') f.levels ∘ₗ loopMap m f S q P) := by
  have := (D.pair a b hab).finite_generator
  have := (D.pair i j hij).finite_generator
  refine ⟨(h'.isEquivariantChainMap_loopMap hk hP' hq).comp hc,
    hc.comp (h.isEquivariantChainMap_loopMap hk hP hq), ?_⟩
  have f₁ := h.hasFlavour_loopDiscs (m := m) (q := q) hk hP
  rw [hF.levelMap_comp (h'.hasFlavour_loopDiscs (m := m) (q := q) hk hP'), f₁.levelMap_comp hF,
    TwoHandle.convolve_restrictCoeff_right h'.respectsBlock_loopDiscs,
    FlavourLevels.convolve_restrictCoeff h.respectsBlock_loopDiscs]
  have hL := f₁.convolve hF
  rw [FlavourLevels.convolve_restrictCoeff h.respectsBlock_loopDiscs] at hL
  exact e.symm.exists_sub_eq hL (h.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top hk hP)
    (h'.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top hk hP')

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (D.Generator i j)}
  {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}

/-- **The action of a loop commutes with changes of the upper circles** that it does not cross. -/
theorem IsUpperMap.comp_loopMap
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hpair : PairOff D j l q) :
    AreHomotopicAt m P R (loopMap m f S₃ q R ∘ₗ φ) (φ ∘ₗ loopMap m f S₁ q P) := by
  obtain ⟨Q, θ, -, hQ, hθ, -⟩ := id hφ
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have e₁ := trianglePaths_fst (i := i) P Q R hjl
  have e₂ := trianglePaths_snd (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  have hψ := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK
    (by rwa [e₂]) (by rwa [e₂])
  have e := H.rightProduct_loopDiscs (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) hK hq hpair
    (mem_torsionGenerators_of_isTopGenerator hθ) (by
      rw [e₂]
      exact sum_discs_of_isTopGenerator H.snd H.one hQ hθ)
  rw [e₁, e₃] at hψ e
  have h₁ := H.fst.isEquivariantChainMap_loopMap (m := m) H.one hP hq
  have h₃ := H.top.isEquivariantChainMap_loopMap (m := m) H.one hR hq
  exact (h₃.homotopic.comp (hφ.areHomotopicAt H hP hR hψ)).trans
    ((areHomotopicAt_loopMap hq H.fst H.top H.one hP hR (hasFlavour_rightProduct hK (by rwa [e₂]) H)
      (hψ.areHomotopicAt H hP hR hψ).1 e).trans
        ((hψ.areHomotopicAt H hP hR hφ).comp h₁.homotopic))

/-- **The action of a loop commutes with changes of the lower circles** that it does not cross. -/
theorem IsLowerMap.comp_loopMap
    (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) (hpair : PairOff D i j q) :
    AreHomotopicAt m Q R (loopMap m f S₃ q R ∘ₗ φ) (φ ∘ₗ loopMap m f S₂ q Q) := by
  obtain ⟨P, θ, -, hP, hθ, -⟩ := id hφ
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have e₁ := trianglePaths_fst (i := i) P Q R hjl
  have e₂ := trianglePaths_snd (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  have hψ := isLowerMap_leftProduct (m := m) (f := f) (S₂ := S₂) (S₃ := S₃) hij hjl hK
    (by rwa [e₁]) (by rwa [e₁])
  have e := H.leftProduct_loopDiscs (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) hK hq hpair
    (mem_torsionGenerators_of_isTopGenerator hθ) (by
      rw [e₁]
      exact sum_discs_of_isTopGenerator H.fst H.one hP hθ)
  rw [e₂, e₃] at hψ e
  have h₂ := H.snd.isEquivariantChainMap_loopMap (m := m) H.one hQ hq
  have h₃ := H.top.isEquivariantChainMap_loopMap (m := m) H.one hR hq
  exact (h₃.homotopic.comp (hφ.areHomotopicAt H hQ hR hψ)).trans
    ((areHomotopicAt_loopMap hq H.snd H.top H.one hQ hR (hasFlavour_leftProduct hK (by rwa [e₁]) H)
      (hψ.areHomotopicAt H hQ hR hψ).1 e).trans
        ((hψ.areHomotopicAt H hQ hR hφ).comp h₂.homotopic))

end Maps

end FurtherProofs.FloerNaturality
