/-
The two-form of the connections descends to the classes of flat connections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Descent
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Descent of the two-form

A bilinear form `w` on the variations of connections that is invariant under gauge transformations
and kills exact variations against closed ones is the pull-back of a two-form on the manifold of
classes of flat connections; this form is smooth and closed when `w` is smooth and closed on
families, and nondegenerate when `w` is nondegenerate on closed variations modulo exact ones.

## Main results

* `ChernSimons.StarModuli.exists_descendedForm`
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]

variable (D P) in
/-- What the descent uses of the two-form `w` and of the differential `dπ` of the projection to
the classes. -/
structure DescentData (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
    (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)) :
    Prop where
  self_eq_zero : ∀ a, w a a = 0
  exists_section : ∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P),
    IsOpen U ∧ m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)
  contMDiff_mk : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
      ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v)
  mfderiv_eq : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
    P.HasVariation (fun t => (γ t).1) 0 1 a →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a
  eq_zero_iff : ∀ (A : flatStar D P) (a : P.Variation),
    a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      (dπ A a = 0 ↔ P.IsExactVariation A.1 a)
  exists_variation : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (γ : V → P.Connection), P.IsSmoothFamily γ →
      ∃ d : V → V →ₗ[ℝ] P.Variation, (∀ v u, P.HasVariation γ v u (d v u)) ∧
        ∀ u, P.IsSmoothVariationFamily fun v => d v u
  mem_flatTangent : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) → ∀ v u a,
      P.HasVariation (fun v => (γ v).1) v u a →
        a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ v).1.1
  sub_mem : ∀ (A : flatStar D P) (a b : P.Variation),
    a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
    b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      (a - b).1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1
  exact_eq_zero : ∀ (A : flatStar D P) (a b : P.Variation), P.IsExactVariation A.1 a →
    b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 → w a b = 0
  exists_gauge : ∀ A A' : flatStar D P, StarModuli.mk D P A' = StarModuli.mk D P A →
    ∃ φ : P.Gauge, P.IsPullback φ A'.1 A.1
  exists_pullback : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (φ : P.Gauge) (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
      ∃ γ' : V → flatStar D P, P.IsSmoothFamily (fun v => (γ' v).1) ∧
        (∀ v, P.IsPullback φ (γ' v).1 (γ v).1) ∧
        ∀ v x y a b a' b', P.HasVariation (fun v => (γ v).1) v x a →
          P.HasVariation (fun v => (γ v).1) v y b → P.HasVariation (fun v => (γ' v).1) v x a' →
          P.HasVariation (fun v => (γ' v).1) v y b' → w a' b' = w a b

variable {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
  {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}

omit [TopologicalSpace (StarModuli D P)] [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The class of a gauge transform is the class of the connection. -/
theorem mk_eq_of_isPullback {φ : P.Gauge} {A' A : flatStar D P}
    (h : P.IsPullback φ A'.1 A.1) : StarModuli.mk D P A' = StarModuli.mk D P A :=
  (Quot.sound ⟨φ, h⟩ : Quot.mk _ A = Quot.mk _ A').symm

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The differential of the points of a parametrisation has the differential of the coordinates
as inverse. -/
theorem Parametrisation.mfderiv_point_coord (p : Parametrisation D P n)
    (v : EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin n)) :
    @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v
        (mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) X)) = X := by
  have hd : p.domain ∈ 𝓝 (p.point v) := p.mem_nhds ⟨v, rfl⟩
  have hev : p.point ∘ p.coord =ᶠ[𝓝 (p.point v)] id :=
    eventually_of_mem hd fun x hx => p.point_coord hx
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) p.coord (p.point v) :=
    (p.contMDiffOn_coord.contMDiffAt hd).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 n) (𝓡 n) p.point (p.coord (p.point v)) :=
    p.contMDiff_mk.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 n) (𝓡 n) (p.point ∘ p.coord) (p.point v) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) (p.point v)) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_id
  have h2 : mfderiv (𝓡 n) (𝓡 n) (p.point ∘ p.coord) (p.point v) =
      (mfderiv (𝓡 n) (𝓡 n) p.point (p.coord (p.point v))).comp
        (mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)) := mfderiv_comp _ hp hc
  have h3 : @id (EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) (𝓡 n) p.point (p.coord (p.point v))
        (mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) X)) = X :=
    congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T X)
      (h2.symm.trans h1)
  rwa [show p.coord (p.point v) = v from p.coord_mk v] at h3

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The value of `w` on closed variations depends only on their images under `dπ`: it is the
value on the variations of a parametrisation around the class. -/
theorem DescentData.apply_eq (hd : DescentData D P w dπ) (p : Parametrisation D P n)
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → P.Variation}
    (hvar : ∀ v u, P.HasVariation (fun v => (p.family v).1) v u (d v u))
    (v : EuclideanSpace ℝ (Fin n)) {A : flatStar D P} (hA : StarModuli.mk D P A = p.point v)
    {a b : P.Variation} (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1)
    (hb : b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1) :
    w a b = w (d v (mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
        (@id (EuclideanSpace ℝ (Fin n)) (dπ A a))))
      (d v (mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
        (@id (EuclideanSpace ℝ (Fin n)) (dπ A b)))) := by
  obtain ⟨φ, hφ⟩ := hd.exists_gauge (p.family v) A hA
  obtain ⟨γ', hγ', hpull, hinv⟩ := hd.exists_pullback _ φ p.family p.isSmooth
  obtain rfl : γ' v = A := Subtype.ext (Subtype.ext ((hpull v).trans hφ.symm))
  obtain ⟨d', hd', -⟩ := hd.exists_variation _ _ hγ'
  set x : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
    (@id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) a))
  set y : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
    (@id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) b))
  have himage : ∀ u, @id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) (d' v u)) =
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v u) := fun u => by
    rw [← mfderiv_mk hd.mfderiv_eq hγ' (hd.contMDiff_mk _ γ' hγ') (hd' v u)]
    have he : (fun v => StarModuli.mk D P (γ' v)) = p.point :=
      funext fun v => mk_eq_of_isPullback (hpull v)
    exact congrArg (fun f => @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f v u)) he
  have key : ∀ {c : P.Variation} (u : EuclideanSpace ℝ (Fin n)),
      c.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ' v).1.1 →
      u = mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
        (@id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) c)) →
      ∀ e : P.Variation, e.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ' v).1.1 →
        w c e = w (d' v u) e := by
    intro c u hc hu e he
    have hmem := hd.mem_flatTangent _ γ' hγ' v u _ (hd' v u)
    have h0 : dπ (γ' v) (c - d' v u) = 0 := by
      have h1 : @id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) (d' v u)) =
          @id (EuclideanSpace ℝ (Fin n)) (dπ (γ' v) c) := by
        rw [himage, hu]
        exact p.mfderiv_point_coord v _
      rw [map_sub, sub_eq_zero]
      exact h1.symm
    have := hd.exact_eq_zero _ _ e ((hd.eq_zero_iff _ _ (hd.sub_mem _ _ _ hc hmem)).1 h0) he
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  have hskew : ∀ c e, w c e = -w e c := fun c e => by
    have := hd.self_eq_zero (c + e)
    simp only [map_add, LinearMap.add_apply, hd.self_eq_zero] at this
    linarith
  rw [key x ha rfl b hb, hskew, key y hb rfl _ (hd.mem_flatTangent _ γ' hγ' v x _ (hd' v x)),
    ← hskew]
  exact hinv v x y _ _ _ _ (hvar v x) (hvar v y) (hd' v x) (hd' v y)

/-- The two-form descends to the manifold of classes: a smooth closed form, nondegenerate when
`w` is nondegenerate on closed variations modulo exact ones. -/
theorem exists_descendedForm (hd : DescentData D P w dπ)
    (hsmooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (a b : V → P.Variation), P.IsSmoothVariationFamily a → P.IsSmoothVariationFamily b →
        ContDiff ℝ ∞ fun v => w (a v) (b v))
    (hclosed : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection) (d : V → V → P.Variation),
      P.IsSmoothFamily γ → (∀ v u, P.HasVariation γ v u (d v u)) →
      ∀ v x y z : V, fderiv ℝ (fun v' => w (d v' y) (d v' z)) v x +
        fderiv ℝ (fun v' => w (d v' z) (d v' x)) v y +
        fderiv ℝ (fun v' => w (d v' x) (d v' y)) v z = 0) :
    ∃ wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
      (∀ (A : flatStar D P) (a b : P.Variation),
        a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
      ∀ (p : Parametrisation D P n) (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
          P.Variation), (∀ v u, P.HasVariation (fun v => (p.family v).1) v u (d v u)) →
        ∀ v x y, wbar (p.point v)
          ![mfderiv (𝓡 n) (𝓡 n) p.point v x, mfderiv (𝓡 n) (𝓡 n) p.point v y] =
            w (d v x) (d v y) := by
  choose q hq using exists_parametrisation hd.exists_section
  choose d hvar hdsm using fun p : Parametrisation D P n => hd.exists_variation _ _ p.isSmooth
  -- the value at a class, read in the parametrisation chosen there
  let T : StarModuli D P → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun m =>
    mfderiv (𝓡 n) (𝓡 n) (q m).coord m
  let bil : StarModuli D P →
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := fun m =>
    w.compl₁₂ ((d (q m) ((q m).coord m)).comp (T m).toLinearMap)
      ((d (q m) ((q m).coord m)).comp (T m).toLinearMap)
  set val : StarModuli D P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m X Y => bil m X Y
  have hw : ∀ (A : flatStar D P) (a b : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      val (StarModuli.mk D P A) (@id (EuclideanSpace ℝ (Fin n)) (dπ A a))
        (@id (EuclideanSpace ℝ (Fin n)) (dπ A b)) = w a b := fun A a b ha hb => by
    set m := StarModuli.mk D P A
    have hm : (q m).point ((q m).coord m) = m := (q m).point_coord (hq m)
    have := hd.apply_eq (q m) (hvar (q m)) ((q m).coord m) hm.symm ha hb
    rw [hm] at this
    exact this.symm
  -- the same value in every parametrisation
  have hfam : ∀ (p : Parametrisation D P n) (v u : EuclideanSpace ℝ (Fin n)),
      (d p v u).1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (p.family v).1.1 ∧
      @id (EuclideanSpace ℝ (Fin n)) (dπ (p.family v) (d p v u)) =
        @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v u) := fun p v u =>
    ⟨hd.mem_flatTangent _ _ p.isSmooth v u _ (hvar p v u),
      (mfderiv_mk hd.mfderiv_eq p.isSmooth p.contMDiff_mk (hvar p v u)).symm⟩
  have hpoint : ∀ (p : Parametrisation D P n) (v x y : EuclideanSpace ℝ (Fin n)),
      val (p.point v) (@id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v x))
        (@id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v y)) =
      w (d p v x) (d p v y) := fun p v x y => by
    rw [← (hfam p v x).2, ← (hfam p v y).2]
    exact hw _ _ _ (hfam p v x).1 (hfam p v y).1
  have hskew : ∀ c e, w c e = -w e c := fun c e => by
    have := hd.self_eq_zero (c + e)
    simp only [map_add, LinearMap.add_apply, hd.self_eq_zero] at this
    linarith
  -- linearity, through a parametrisation
  have hlin : ∀ m, ∃ Ω : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ X Y, Ω ![X, Y] = val m X Y := fun m =>
    Goldman.exists_twoForm (bil m) fun _ _ => hskew _ _
  choose Ω hΩ using hlin
  have hp2 : ∀ (p : Parametrisation D P n) (v x y : EuclideanSpace ℝ (Fin n)),
      Ω (p.point v) ![@id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v x),
        @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) p.point v y)] =
      w (d p v x) (d p v y) := fun p v x y => (hΩ _ _ _).trans (hpoint p v x y)
  -- a parametrisation reads the form as a smooth closed form on the parameters
  have hloc : ∀ p : Parametrisation D P n, ∃ β : (v : EuclideanSpace ℝ (Fin n)) →
      TangentSpace (𝓡 n) v [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞
        (show EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ from β) ∧
      Manifold.extDeriv (𝓡 n) β = 0 ∧
      ∀ x ∈ p.domain, Ω x = Manifold.pullback (𝓡 n) (𝓡 n) p.coord β x := fun p => by
    choose β hβ using fun v => Goldman.exists_twoForm (w.compl₁₂ (d p v) (d p v))
      fun _ _ => hskew _ _
    have hβs : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun v => Goldman.contDiffAt_twoForm
      fun x y => (hsmooth _ _ _ (hdsm p x) (hdsm p y)).contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v => hβ v x y)
    refine ⟨β, hβs, ?_, fun x hx => ?_⟩
    · funext v
      refine (congrFun (Manifold.extDeriv_self β) v).trans ?_
      refine ContinuousAlternatingMap.ext fun m => ?_
      rw [_root_.extDeriv_apply (hβs.differentiable (by simp) v)]
      have h := hclosed _ _ (fun v u => d p v u) p.isSmooth (hvar p) v (m 0) (m 1) (m 2)
      have h0 : Fin.removeNth (0 : Fin 3) m = ![m 1, m 2] := by
        funext j; fin_cases j <;> rfl
      have h1 : Fin.removeNth (1 : Fin 3) m = ![m 0, m 2] := by
        funext j; fin_cases j <;> rfl
      have h2 : Fin.removeNth (2 : Fin 3) m = ![m 0, m 1] := by
        funext j; fin_cases j <;> rfl
      rw [Fin.sum_univ_three, h0, h1, h2]
      simp only [hβ, LinearMap.compl₁₂_apply]
      have hneg : fderiv ℝ (fun v' => w (d p v' (m 0)) (d p v' (m 2))) v (m 1) =
          -fderiv ℝ (fun v' => w (d p v' (m 2)) (d p v' (m 0))) v (m 1) := by
        rw [show (fun v' => w (d p v' (m 0)) (d p v' (m 2))) =
          fun v' => -w (d p v' (m 2)) (d p v' (m 0)) from funext fun v' => hskew _ _,
            fderiv_fun_neg]
        simp
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
        neg_one_sq]
      rw [hneg]
      refine Eq.trans ?_ h
      ring
    · obtain ⟨v, rfl⟩ := hx
      refine ContinuousAlternatingMap.ext_fin_two fun X Y => ?_
      refine Eq.trans ?_ (congrArg (fun u : Fin 2 → EuclideanSpace ℝ (Fin n) =>
        β (p.coord (p.point v)) u) (funext fun i => by fin_cases i <;> rfl) :
          β (p.coord (p.point v))
            ![mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) X,
              mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) Y] =
          Manifold.pullback (𝓡 n) (𝓡 n) p.coord β (p.point v) ![X, Y])
      rw [show p.coord (p.point v) = v from p.coord_mk v]
      refine Eq.trans ?_ (hβ v _ _).symm
      refine Eq.trans ?_ (hp2 p v _ _)
      exact congrArg (Ω (p.point v)) (congrArg₂
        (fun a b : EuclideanSpace ℝ (Fin n) => (![a, b] : Fin 2 → EuclideanSpace ℝ (Fin n)))
        (p.mfderiv_point_coord v X).symm (p.mfderiv_point_coord v Y).symm)
  have hat : ∀ (p : Parametrisation D P n), ∀ x ∈ p.domain,
      ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ p.coord y := fun p x hx =>
    (p.isOpen_range.eventually_mem hx).mono fun y hy =>
      p.contMDiffOn_coord.contMDiffAt (p.mem_nhds hy)
  refine ⟨Ω, ?_, ?_, fun A a b ha hb => (hΩ _ _ _).trans (hw A a b ha hb), ?_⟩
  · refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun m => ?_
    obtain ⟨β, hβs, -, hΩβ⟩ := hloc (q m)
    have hev : ∀ᶠ y in 𝓝 m, Ω y = Manifold.pullback (𝓡 n) (𝓡 n) (q m).coord β y :=
      eventually_of_mem ((q m).mem_nhds (hq m)) hΩβ
    have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 n) m
      (mem_extChartAt_target m) (by rwa [(extChartAt (𝓡 n) m).left_inv (mem_extChartAt_source m)])
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (heq.self_of_nhdsWithin (mem_range_self _))
    refine Manifold.contDiffWithinAt_formInChart_pullback (hat (q m) m (hq m)) ?_
    rw [Manifold.formInChart_modelSpace]
    exact hβs.contDiffAt.contDiffWithinAt
  · funext m
    obtain ⟨β, hβs, hβc, hΩβ⟩ := hloc (q m)
    rw [Manifold.extDeriv_congr_of_eqOn (q m).isOpen_range hΩβ (hq m),
      Manifold.extDeriv_pullback_apply (hat (q m) m (hq m)) (by
        rw [Manifold.formInChart_modelSpace]
        exact (hβs.differentiable (by simp) _).differentiableWithinAt), hβc]
    rfl
  · intro p d' hd' v x y
    refine Eq.trans (hp2 p v x y) ?_
    rw [← hw (p.family v) _ _ (hfam p v x).1 (hfam p v y).1,
      ← hw (p.family v) _ _ (hd.mem_flatTangent _ _ p.isSmooth v x _ (hd' v x))
        (hd.mem_flatTangent _ _ p.isSmooth v y _ (hd' v y)), (hfam p v x).2, (hfam p v y).2,
      ← mfderiv_mk hd.mfderiv_eq p.isSmooth p.contMDiff_mk (hd' v x),
      ← mfderiv_mk hd.mfderiv_eq p.isSmooth p.contMDiff_mk (hd' v y)]
    rfl

end ChernSimons.StarModuli
