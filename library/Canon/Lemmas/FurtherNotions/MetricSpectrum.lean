/-
Infinite loop spaces from metric spaces.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Infinite loop spaces from metric spaces

Let `Z₀, Z₁, …` be pointed metric spaces with maps `Zₙ → ΩZₙ₊₁` that keep distances. The completion
of the union of `Zₙ ⊆ ΩZₙ₊₁ ⊆ Ω²Zₙ₊₂ ⊆ …` is the `n`-th space of an infinite loop sequence, if close
points of every `Zₙ` are joined by short paths, continuously in both ends.

## Main definitions

* `MetricSpectrum.Prespectrum`: the metric spaces and maps.
* `MetricSpectrum.Prespectrum.loopSequence`: their infinite loop sequence.

## Main statements

* `MetricSpectrum.Prespectrum.exists_path`: a path in the completed union is near to a path in one
  of the spaces `ΩᵏZₙ₊ₖ`.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace MetricSpectrum

/-- A metric space with a base point. -/
structure Pointed where
  /-- The points. -/
  X : Type
  /-- The distance. -/
  [metric : MetricSpace X]
  /-- The base point. -/
  pt : X

instance (P : Pointed) : MetricSpace P.X := P.metric

variable {P Q : Pointed}

/-- The based loops with the uniform distance. -/
abbrev loops (P : Pointed) : Pointed where
  X := {γ : C(I, P.X) // γ 0 = P.pt ∧ γ 1 = P.pt}
  pt := ⟨.const I P.pt, rfl, rfl⟩

/-- A map that keeps distances and the base point. -/
structure Emb (P Q : Pointed) where
  /-- The map. -/
  toFun : P.X → Q.X
  isometry : Isometry toFun
  map_pt : toFun P.pt = Q.pt

/-- Composition of loops with a map. -/
def Emb.loops (f : Emb P Q) : Emb (loops P) (loops Q) where
  toFun γ := ⟨⟨fun t => f.toFun (γ.1 t), f.isometry.continuous.comp γ.1.continuous⟩,
    (congrArg f.toFun γ.2.1).trans f.map_pt, (congrArg f.toFun γ.2.2).trans f.map_pt⟩
  isometry := Isometry.of_dist_eq fun γ δ => by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun t => ?_
      exact (f.isometry.dist_eq _ _).trans_le (ContinuousMap.dist_apply_le_dist t)
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun t => ?_
      rw [← f.isometry.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (f := ⟨fun t => f.toFun (γ.1 t), _⟩)
        (g := ⟨fun t => f.toFun (δ.1 t), _⟩) t
  map_pt := Subtype.ext (ContinuousMap.ext fun _ => f.map_pt)

/-- Close points are joined by short paths, continuously in both ends. -/
def IsEquiconnected (P : Pointed) : Prop :=
  ∃ h : C({p : P.X × P.X // dist p.1 p.2 < 1} × I, P.X),
    ∀ p, h (p, 0) = p.1.1 ∧ h (p, 1) = p.1.2 ∧ ∀ s, dist (h (p, s)) p.1.1 ≤ 2 * dist p.1.1 p.1.2

theorem isEquiconnected_loops (hP : IsEquiconnected P) : IsEquiconnected (loops P) := by
  obtain ⟨h, hh⟩ := hP
  have hd (p : {p : (loops P).X × (loops P).X // dist p.1 p.2 < 1}) (t : I) :
      dist (p.1.1.1 t) (p.1.2.1 t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt p.2
  have hpt (p : {p : P.X × P.X // dist p.1 p.2 < 1}) (hp : p.1.1 = p.1.2) (s : I) :
      h (p, s) = p.1.1 := by
    have := (hh p).2.2 s
    rw [← hp, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  let F (q : {p : (loops P).X × (loops P).X // dist p.1 p.2 < 1} × I) : C(I, P.X) :=
    ⟨fun t => h (⟨(q.1.1.1.1 t, q.1.1.2.1 t), hd q.1 t⟩, q.2), by fun_prop⟩
  have hF : Continuous F := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [F, Function.uncurry_def, ContinuousMap.coe_mk]
    refine h.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
      ?_)
    all_goals fun_prop
  refine ⟨⟨fun q => ⟨F q, ?_, ?_⟩, hF.subtype_mk _⟩, fun p => ⟨?_, ?_, fun s => ?_⟩⟩
  · exact (hpt _ (q.1.1.1.2.1.trans q.1.1.2.2.1.symm) _).trans q.1.1.1.2.1
  · exact (hpt _ (q.1.1.1.2.2.trans q.1.1.2.2.2.symm) _).trans q.1.1.1.2.2
  · exact Subtype.ext (ContinuousMap.ext fun t => (hh _).1)
  · exact Subtype.ext (ContinuousMap.ext fun t => (hh _).2.1)
  · refine (ContinuousMap.dist_le (by positivity)).2 fun t => ((hh _).2.2 s).trans ?_
    have := ContinuousMap.dist_apply_le_dist (f := p.1.1.1) (g := p.1.2.1) t
    gcongr
    exact this

/-- Metric spaces `Z_n` with maps `Z_n → ΩZ_{n+1}` that keep distances. -/
structure Prespectrum where
  /-- The spaces. -/
  Z : ℕ → Pointed
  /-- The maps to loops. -/
  susp : ∀ n, Emb (Z n) (loops (Z (n + 1)))
  isEquiconnected : ∀ n, IsEquiconnected (Z n)

namespace Prespectrum

variable (E : Prespectrum)

/-- The `k`-fold loops `Ω^k Z_{n+k}`. -/
def stage : ℕ → ℕ → Pointed
  | 0, n => E.Z n
  | k + 1, n => loops (stage k (n + 1))

/-- The maps `Ω^k Z_{n+k} → Ω^{k+1} Z_{n+k+1}`. -/
def bond : ∀ k n, Emb (E.stage k n) (E.stage (k + 1) n)
  | 0, n => E.susp n
  | k + 1, n => (bond k (n + 1)).loops

theorem isEquiconnected_stage : ∀ k n, IsEquiconnected (E.stage k n)
  | 0, n => E.isEquiconnected n
  | k + 1, n => isEquiconnected_loops (isEquiconnected_stage k (n + 1))

/-- The union of the spaces `Ω^k Z_{n+k}`. -/
abbrev Union (n : ℕ) : Type := InductiveLimit fun k => (E.bond k n).isometry

/-- The completed union of the spaces `Ω^k Z_{n+k}`. -/
abbrev Limit (n : ℕ) : Type := UniformSpace.Completion (E.Union n)

/-- The inclusion of `Ω^k Z_{n+k}` in the union. -/
def toUnion (k n : ℕ) : (E.stage k n).X → E.Union n :=
  toInductiveLimit (fun k => (E.bond k n).isometry) k

/-- The inclusion of `Ω^k Z_{n+k}` in the completed union. -/
def ι (k n : ℕ) (x : (E.stage k n).X) : E.Limit n := (E.toUnion k n x : E.Limit n)

variable {E}

theorem isometry_toUnion (k n : ℕ) : Isometry (E.toUnion k n) := toInductiveLimit_isometry _ k

theorem isometry_ι (k n : ℕ) : Isometry (E.ι k n) :=
  UniformSpace.Completion.coe_isometry.comp (isometry_toUnion k n)

theorem toUnion_bond (k n : ℕ) (x : (E.stage k n).X) :
    E.toUnion (k + 1) n ((E.bond k n).toFun x) = E.toUnion k n x :=
  congrFun (toInductiveLimit_commute (fun k => (E.bond k n).isometry) k) x

theorem ι_bond (k n : ℕ) (x : (E.stage k n).X) :
    E.ι (k + 1) n ((E.bond k n).toFun x) = E.ι k n x :=
  congrArg _ (toUnion_bond k n x)

theorem exists_toUnion {n : ℕ} (u : E.Union n) : ∃ k x, E.toUnion k n x = u := by
  obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.exists_rep u
  exact ⟨k, x, rfl⟩

/-- A stage embeds in every later stage. -/
theorem exists_later {k l : ℕ} (n : ℕ) (h : k ≤ l) : ∃ f : (E.stage k n).X → (E.stage l n).X,
    Isometry f ∧ ∀ x, E.ι l n (f x) = E.ι k n x := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨id, isometry_id, fun _ => rfl⟩
  | succ l _ ih =>
    obtain ⟨f, hf, hfx⟩ := ih
    exact ⟨_, (E.bond l n).isometry.comp hf, fun x => (ι_bond l n _).trans (hfx x)⟩

theorem ι_pt (k n : ℕ) : E.ι k n (E.stage k n).pt = E.ι 0 n (E.stage 0 n).pt := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← ih, ← ι_bond k, (E.bond k n).map_pt]

/-- The halves of the interval. -/
def half (b : Bool) : C(I, I) where
  toFun t := ⟨((bif b then 1 else 0) + (t : ℝ)) / 2, by
    have := t.2.1; have := t.2.2
    cases b <;> constructor <;> simp <;> linarith⟩
  continuous_toFun := by fun_prop

/-- Paths in the completed union are near to paths in a stage. -/
theorem exists_path {n : ℕ} {ε : ℝ} (hε : 3 * ε < 1) (m : ℕ) : ∀ (γ : C(I, E.Limit n)),
    (∀ s t : I, |(s : ℝ) - t| ≤ (1 / 2) ^ m → dist (γ s) (γ t) < ε) →
    ∀ (k : ℕ) (a b : (E.stage k n).X), dist (E.ι k n a) (γ 0) < ε → dist (E.ι k n b) (γ 1) < ε →
    ∃ (l : ℕ) (p : C(I, (E.stage l n).X)), E.ι l n (p 0) = E.ι k n a ∧
      E.ι l n (p 1) = E.ι k n b ∧ ∀ t, dist (E.ι l n (p t)) (γ t) < 8 * ε := by
  induction m with
  | zero =>
    intro γ hγ k a b ha hb
    have hγ' (s t : I) : dist (γ s) (γ t) < ε := hγ s t (by
      rw [pow_zero, abs_le]
      constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2])
    have hab : dist a b < 3 * ε := by
      rw [← (isometry_ι k n).dist_eq]
      have := dist_triangle4 (E.ι k n a) (γ 0) (γ 1) (E.ι k n b)
      have := hγ' 0 1
      rw [dist_comm] at hb
      linarith
    obtain ⟨h, hh⟩ := E.isEquiconnected_stage k n
    refine ⟨k, ⟨fun s => h (⟨(a, b), hab.trans hε⟩, s), by fun_prop⟩, ?_, ?_, fun t => ?_⟩
    · exact congrArg _ (hh _).1
    · exact congrArg _ (hh _).2.1
    · have h1 := (hh ⟨(a, b), hab.trans hε⟩).2.2 t
      rw [← (isometry_ι k n).dist_eq] at h1
      have := hγ' 0 t
      refine (dist_triangle4 _ (E.ι k n a) (γ 0) _).trans_lt ?_
      simp only [ContinuousMap.coe_mk] at h1 ⊢
      linarith
  | succ m ih =>
    intro γ hγ k a b ha hb
    have hhalf (c : Bool) (s t : I) (hst : |(s : ℝ) - t| ≤ (1 / 2) ^ m) :
        dist ((γ.comp (half c)) s) ((γ.comp (half c)) t) < ε := by
      refine hγ _ _ ?_
      rw [pow_succ, show ((half c s : I) : ℝ) - half c t = (s - t) * (1 / 2) by
        simp only [half, ContinuousMap.coe_mk]; ring, abs_mul, abs_of_pos (one_half_pos (α := ℝ))]
      gcongr
    have hmid : half false 1 = half true 0 := Subtype.ext (by simp [half])
    obtain ⟨u, hu⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (γ (half false 1))
      (dist_nonneg.trans_lt ha)
    obtain ⟨k', x, rfl⟩ := exists_toUnion u
    rw [dist_comm] at hu
    obtain ⟨f, -, hf⟩ := exists_later (E := E) n (le_max_left k k')
    obtain ⟨g, -, hg⟩ := exists_later (E := E) n (le_max_right k k')
    have h0 : half false 0 = 0 := Subtype.ext (by simp [half])
    have h1 : half true 1 = 1 := Subtype.ext (by norm_num [half])
    obtain ⟨l₁, p₁, hp₁, hp₁', hp₁γ⟩ := ih (γ.comp (half false)) (hhalf false) _ (f a) (g x)
      (by rw [hf, ContinuousMap.comp_apply, h0]; exact ha) (by rw [hg]; exact hu)
    obtain ⟨l₂, p₂, hp₂, hp₂', hp₂γ⟩ := ih (γ.comp (half true)) (hhalf true) _ (g x) (f b)
      (by rw [hg, ContinuousMap.comp_apply, ← hmid]; exact hu)
      (by rw [hf, ContinuousMap.comp_apply, h1]; exact hb)
    obtain ⟨F, hFi, hF⟩ := exists_later (E := E) n (le_max_left l₁ l₂)
    obtain ⟨G, hGi, hG⟩ := exists_later (E := E) n (le_max_right l₁ l₂)
    have hj : F (p₁ 1) = G (p₂ 0) := (isometry_ι _ n).injective (by
      rw [hF, hG, hp₁', hp₂])
    let q₁ : Path (F (p₁ 0)) (F (p₁ 1)) := ⟨⟨_, hFi.continuous.comp p₁.continuous⟩, rfl, rfl⟩
    let q₂ : Path (F (p₁ 1)) (G (p₂ 1)) := ⟨⟨_, hGi.continuous.comp p₂.continuous⟩, hj.symm, rfl⟩
    refine ⟨max l₁ l₂, (q₁.trans q₂).toContinuousMap, ?_, ?_, fun t => ?_⟩
    · exact (congrArg _ (q₁.trans q₂).source).trans ((hF _).trans (hp₁.trans (hf a)))
    · exact (congrArg _ (q₁.trans q₂).target).trans ((hG _).trans (hp₂'.trans (hf b)))
    · rw [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with ht
      · have h := hp₁γ ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
        rwa [← hF, ContinuousMap.comp_apply, show half false ⟨2 * t, _⟩ = t from
          Subtype.ext (by simp [half])] at h
      · have h := hp₂γ ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
        rwa [← hG, ContinuousMap.comp_apply, show half true ⟨2 * t - 1, _⟩ = t from
          Subtype.ext (by simp [half])] at h

/-- The completed union as a space with a base point. -/
abbrev limit (E : Prespectrum) (n : ℕ) : Pointed := ⟨E.Limit n, E.ι 0 n (E.stage 0 n).pt⟩

/-- A stage in the completed union. -/
def inLimit (E : Prespectrum) (k n : ℕ) : Emb (E.stage k n) (E.limit n) :=
  ⟨E.ι k n, isometry_ι k n, ι_pt k n⟩

/-- The loops that a point of a stage gives. -/
def toLoops (E : Prespectrum) (k n : ℕ) (x : (E.stage k n).X) : (loops (E.limit (n + 1))).X :=
  (E.inLimit k (n + 1)).loops.toFun ((E.bond k n).toFun x)

theorem isometry_toLoops (k n : ℕ) : Isometry (E.toLoops k n) :=
  (E.inLimit k (n + 1)).loops.isometry.comp (E.bond k n).isometry

theorem toLoops_bond (k n : ℕ) (x : (E.stage k n).X) :
    E.toLoops (k + 1) n ((E.bond k n).toFun x) = E.toLoops k n x :=
  Subtype.ext (ContinuousMap.ext fun _ => ι_bond k (n + 1) _)

theorem exists_later' {k l : ℕ} (n : ℕ) (h : k ≤ l) (x : (E.stage k n).X) :
    ∃ y, E.toUnion l n y = E.toUnion k n x ∧ E.toLoops l n y = E.toLoops k n x := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨x, rfl, rfl⟩
  | succ l _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    exact ⟨_, (toUnion_bond l n y).trans hy, (toLoops_bond l n y).trans hy'⟩

theorem dist_toLoops {k l n : ℕ} (x : (E.stage k n).X) (y : (E.stage l n).X) :
    dist (E.toLoops k n x) (E.toLoops l n y) = dist (E.toUnion k n x) (E.toUnion l n y) := by
  obtain ⟨x', hx, hx'⟩ := exists_later' n (le_max_left k l) x
  obtain ⟨y', hy, hy'⟩ := exists_later' n (le_max_right k l) y
  rw [← hx, ← hy, ← hx', ← hy', (isometry_toLoops _ n).dist_eq,
    (isometry_toUnion _ n).dist_eq]

/-- The loops that a point of the union gives. -/
def unionToLoops (E : Prespectrum) (n : ℕ) (u : E.Union n) : (loops (E.limit (n + 1))).X :=
  E.toLoops _ n (exists_toUnion u).choose_spec.choose

theorem unionToLoops_toUnion {k n : ℕ} (x : (E.stage k n).X) :
    E.unionToLoops n (E.toUnion k n x) = E.toLoops k n x := by
  rw [← dist_eq_zero, unionToLoops, dist_toLoops,
    (exists_toUnion (E.toUnion k n x)).choose_spec.choose_spec, dist_self]

theorem isometry_unionToLoops (n : ℕ) : Isometry (E.unionToLoops n) :=
  Isometry.of_dist_eq fun u v => by
    obtain ⟨k, x, rfl⟩ := exists_toUnion u
    obtain ⟨l, y, rfl⟩ := exists_toUnion v
    rw [unionToLoops_toUnion, unionToLoops_toUnion, dist_toLoops]

theorem denseRange_unionToLoops (n : ℕ) : DenseRange (E.unionToLoops n) := by
  refine Metric.denseRange_iff.2 fun γ r hr => ?_
  let ε := min (r / 8) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, hγ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.1.continuous) ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  obtain ⟨k, p, hp, hp', h⟩ := exists_path (E := E) (ε := ε)
    (by linarith [min_le_right (r / 8) (1 / 4)]) m γ.1
    (fun s t hst => hγ (hst.trans_lt hm)) 0 (E.stage 0 (n + 1)).pt (E.stage 0 (n + 1)).pt
    (by rwa [γ.2.1, dist_self]) (by rwa [γ.2.2, dist_self])
  have hb {x} (hx : E.ι k (n + 1) x = E.ι 0 (n + 1) (E.stage 0 (n + 1)).pt) :
      x = (E.stage k (n + 1)).pt :=
    (isometry_ι k (n + 1)).injective (hx.trans (ι_pt k (n + 1)).symm)
  let q : (E.stage (k + 1) n).X := ⟨p, hb hp, hb hp'⟩
  refine ⟨E.toUnion (k + 1) n q, ?_⟩
  rw [unionToLoops_toUnion, dist_comm]
  refine (ContinuousMap.dist_lt_iff hr).2 fun t => ?_
  calc dist ((E.toLoops (k + 1) n q).1 t) (γ.1 t)
      = dist (E.ι k (n + 1) (p t)) (γ.1 t) := by rw [← ι_bond k (n + 1) (p t)]; rfl
    _ < 8 * ε := h t
    _ ≤ r := by linarith [min_le_left (r / 8) (1 / 4)]

/-- **The completed union is the space of based loops in the next one.** -/
def toLoopsEquiv (E : Prespectrum) (n : ℕ) : E.Limit n ≃ᵤ (loops (E.limit (n + 1))).X :=
  UniformSpace.Completion.cPkg.compareEquiv
    { space := (loops (E.limit (n + 1))).X
      coe := E.unionToLoops n
      uniformStruct := inferInstance
      complete := ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
        (isClosed_eq (continuous_eval_const 1) continuous_const)).completeSpace_coe
      separation := inferInstance
      isUniformInducing := (isometry_unionToLoops n).isUniformInducing
      dense := denseRange_unionToLoops n }

theorem toLoopsEquiv_ι (k n : ℕ) (x : (E.stage k n).X) :
    E.toLoopsEquiv n (E.ι k n x) = E.toLoops k n x :=
  (AbstractCompletion.compare_coe _ _ _).trans (unionToLoops_toUnion x)

/-- Loops are paths from the base point to itself. -/
def _root_.MetricSpectrum.loopsHomeomorph (P : Pointed) : (loops P).X ≃ₜ Path P.pt P.pt where
  toFun γ := ⟨γ.1, γ.2.1, γ.2.2⟩
  invFun γ := ⟨γ.toContinuousMap, γ.source, γ.target⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_dom.subtype_mk _

theorem toLoopsEquiv_pt (n : ℕ) :
    E.toLoopsEquiv n (E.limit n).pt = (loops (E.limit (n + 1))).pt :=
  (toLoopsEquiv_ι 0 n _).trans ((congrArg _ (E.bond 0 n).map_pt).trans
    (E.inLimit 0 (n + 1)).loops.map_pt)

open CategoryTheory PointedTopCat

/-- **The infinite loop sequence of a metric prespectrum.** -/
def loopSequence (E : Prespectrum) : LoopSequence.{0} ⊤ where
  obj i := .of (E.limit i).X (E.limit i).pt
  iso i _ := Under.isoMk (TopCat.isoOfHomeo
      ((E.toLoopsEquiv i).toHomeomorph.trans (loopsHomeomorph (E.limit (i + 1)))))
    (by
      ext ⟨⟩
      exact congrArg (loopsHomeomorph _) (toLoopsEquiv_pt i))

end Prespectrum

end MetricSpectrum
