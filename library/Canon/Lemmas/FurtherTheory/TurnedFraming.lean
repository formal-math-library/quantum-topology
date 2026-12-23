import Canon.Bordism.Higher.Postcompose
import Canon.CobordismProgram.FreeBoundary

/-!
# Turning the framing of a bordism with free boundary along the bordism

A continuous family of linear automorphisms of `ℝ^(n+1)` that depends on the point of the box turns
the framing of a bordism with free boundary into another one.  When the family is joined to the
identity by a path that does not move the framing along the free boundary, the two bordisms are
joined by an edge.

## Main definitions

* `FreeBoundary.postAt Φ`: the map of graph spaces given by a family of maps of bundles.
* `FreeBoundary.planeTurn j φ`: the rotation of `ℝ^(n+1)` through the angle `φ` in the plane of the
  coordinate `j` and the last one.

## Main results

* `FreeBoundary.exists_postAt`: structured simplices with structures changed along a family that
  depends on the point of the box.
* `FreeBoundary.exists_turned`: the same for framed bordisms with free boundary.
* `FreeBoundary.exists_π₀_mk_eq_turned`: turning along a path of families does not change the
  component.
* `FreeBoundary.exists_π₀_mk_eq_planeTurn`: nor does turning through an angle that vanishes along
  the free boundary.
-/

open CategoryTheory Opposite Bundle Simplicial

noncomputable section

namespace FurtherTheory.FreeBoundary

open HigherCat HigherBord CobordismProgram

section General

variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type}

/-- The map of graph spaces given by a map `Φ` of total spaces that depends on a parameter in
`ℝ^d × |Δ^l|_e`: the point of the total space is moved by `Φ` at the box and simplex coordinates. -/
def postAt (Φ : ((Fin d → ℝ) × ExtSimplex l) × TotalSpace F E → TotalSpace F' E')
    (z : GraphInf F E d l) : GraphInf F' E' d l :=
  (z.1, Φ (z.1.1.2, z.2))

variable [TopologicalSpace X] [TopologicalSpace X']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- Following the structure of a structured simplex with a family of fibrewise linear isomorphisms
that depends on the point of the box gives a structured simplex with the same intervals, whose graph
is the image of the graph. -/
theorem exists_postAt {Φ : ((Fin d → ℝ) × ExtSimplex l) × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (σ : StrSimplex F E r n d k l) :
    ∃ τ : StrSimplex F' E' r n d k l, τ.I = σ.I ∧ τ.graphInf = postAt Φ '' σ.graphInf := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  obtain rfl : Φ = fun p => TotalSpace.mk' F' (ψ p.1 p.2.proj) (Ψ p.1 p.2.proj p.2.snd) := funext h
  refine ⟨StrSimplex.ofContinuous σ.toPBordSimplex (fun x => ψ x.1.2 (σ.base x))
    (hψ.comp ((continuous_snd.comp continuous_subtype_val).prodMk σ.continuous_base))
    (fun x => (σ.triv x).trans (Ψ x.1.2 (σ.base x)))
    (hc.comp ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      σ.continuous_triv)), rfl, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact ⟨((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q), ⟨q, rfl⟩, rfl⟩
  · rintro ⟨z', ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩

/-- Following the structures of a tuple of structured bordisms with such a family gives a tuple with
the same intervals and with the images of the graphs. -/
theorem exists_postAt_tuple (q : StableStrTuple F E n d m k l)
    {Φ : ((Fin d → ℝ) × ExtSimplex l) × TotalSpace F E → TotalSpace F' E'} (hΦ : IsFibrewiseIso Φ) :
    ∃ q' : StableStrTuple F' E' n d m k l, q'.1.1 = q.1.1 ∧ ∀ β, q'.1.2 β = postAt Φ '' q.1.2 β := by
  obtain ⟨⟨I, Q⟩, ⟨r, hr⟩, hdisj⟩ := q
  have hsupp : ∀ G : Set (GraphInf F E d l),
      GraphInf.support F' E' (postAt Φ '' G) = GraphInf.support F E G := by
    intro G
    unfold GraphInf.support
    rw [Set.image_image]
    rfl
  refine ⟨⟨(I, fun β => postAt Φ '' Q β), ⟨r, fun β => ?_⟩, fun β β' hβ => ?_⟩, rfl, fun β => rfl⟩
  · obtain ⟨σ, hσ, hσG⟩ := hr β
    obtain ⟨τ, hτ, hτG⟩ := exists_postAt hΦ σ
    exact ⟨τ, hτ.trans hσ, hτG.trans (congrArg _ hσG)⟩
  · show Disjoint (GraphInf.support _ _ (postAt Φ '' Q β)) (GraphInf.support _ _ (postAt Φ '' Q β'))
    rw [hsupp, hsupp]
    exact hdisj hβ

/-- The same for bordisms with coloured boundary. -/
theorem exists_postAt_bdry (p : StableBdryTuple F E n d m k l)
    {Φ : ((Fin d → ℝ) × ExtSimplex l) × TotalSpace F E → TotalSpace F' E'} (hΦ : IsFibrewiseIso Φ) :
    ∃ p' : StableBdryTuple F' E' n d m k l, p'.1.1 = p.1.1 ∧
      ∀ β, p'.1.2 β = postAt Φ '' p.1.2 β := by
  obtain ⟨⟨I, G⟩, q, hI, htr, hG⟩ := p
  obtain ⟨q', hI', hq'⟩ := exists_postAt_tuple q hΦ
  refine ⟨⟨(I, fun β => postAt Φ '' G β), q', hI'.trans hI, fun β => ?_, fun β => ?_⟩, rfl,
    fun β => rfl⟩
  · rw [hq']
    constructor
    · rintro _ ⟨z, hz, rfl⟩ h0
      obtain ⟨z', hz', hpt, hv⟩ := (htr β).1 z hz h0
      exact ⟨_, ⟨z', hz', rfl⟩, hpt, hv⟩
    · rintro i j _ ⟨z, hz, rfl⟩ h0 h1 h2
      obtain ⟨z', hz', hpt, hv⟩ := (htr β).2 i j z hz h0 h1 h2
      exact ⟨_, ⟨z', hz', rfl⟩, hpt, hv⟩
  · rw [hq']
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, h0⟩ := (hG β).le hz
      exact ⟨⟨z, hz, rfl⟩, h0⟩
    · rintro ⟨⟨z, hz, rfl⟩, h0⟩
      exact ⟨z, (hG β).ge ⟨hz, h0⟩, rfl⟩

end General

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- The total space of the trivial bundle with fibre `ℝ^n` over a point. -/
abbrev FrameTotal (n : ℕ) : Type :=
  TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))

/-- Turning the framing of a tuple of framed bordisms with free boundary along a family that
depends on the point of the box gives such a tuple, with the same intervals and with the images of
the graphs, when it does not change the sign of the last coordinate along the free boundary. -/
theorem exists_turned (p : StableFrBdryTuple n d m k l)
    {Φ : ((Fin d → ℝ) × ExtSimplex l) × FrameTotal (n + 1) → FrameTotal (n + 1)}
    (hΦ : IsFibrewiseIso Φ)
    (h : ∀ β, ∀ z ∈ p.1.1.2 β, z.1.1.1 0 = 0 →
      SignType.sign (GraphInf.lastCoord (postAt Φ z)) = SignType.sign (GraphInf.lastCoord z)) :
    ∃ p' : StableFrBdryTuple n d m k l, p'.1.1.1 = p.1.1.1 ∧
      ∀ β, p'.1.1.2 β = postAt Φ '' p.1.1.2 β := by
  obtain ⟨p', hI, hG⟩ := exists_postAt_bdry p.1 hΦ
  refine ⟨⟨p', fun β => ?_⟩, hI, hG⟩
  rw [hG]
  rintro _ ⟨z, hz, rfl⟩ h0
  exact (h β z hz h0).trans (p.2 β z hz h0)

/-- A path of families of linear automorphisms of `ℝ^(n+1)`, over the box, that starts at the
identity and is the identity along the free boundary of a framed bordism with free boundary joins
it to the one whose framing is turned along the end of the path. -/
theorem exists_π₀_mk_eq_turned {K : Fin (n + 1) → SimplexCategory}
    (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (R : ℝ × (Fin (n + 1) → ℝ) →
      EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hR : Continuous fun q : (ℝ × (Fin (n + 1) → ℝ)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      R q.1 q.2)
    (h0 : ∀ t v, R (0, t) v = v)
    (hw : ∀ z ∈ p.1.1.2 0, z.1.1.1 0 = 0 → ∀ u v, R (u, z.1.1.2.1) v = v) :
    ∃ p' : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      SSet.π₀.mk p = SSet.π₀.mk p' ∧ p'.1.1.1 = p.1.1.1 ∧
        ∀ z, z ∈ p'.1.1.2 0 ↔
          (z.1, TotalSpace.mk' _ z.2.proj ((R (1, z.1.1.2.1)).symm z.2.snd)) ∈ p.1.1.2 0 := by
  let Φ : ((Fin (n + 1) → ℝ) × ExtSimplex 1) × FrameTotal (n + 1) → FrameTotal (n + 1) :=
    fun q => TotalSpace.mk' _ q.2.proj (R (q.1.2.1 1, q.1.1) q.2.snd)
  have hΦ : IsFibrewiseIso Φ := by
    refine ⟨?_, fun _ x => x, fun s _ => R (s.2.1 1, s.1), continuous_snd, fun _ => rfl⟩
    rw [(Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff]
    refine Continuous.prodMk ((continuous_const (y := PUnit.unit)).congr fun _ => rfl) ?_
    refine hR.comp (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_)
    · exact (continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    · exact continuous_fst.comp continuous_fst
    · exact (continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin (n + 1)))).continuous).comp continuous_snd
  have hs : ∀ (i : Fin 2) (s : ExtSimplex 0),
      (ExtSimplex.map (fun _ : Fin 1 => i) s).1 1 = if i = 1 then 1 else 0 := fun i s => by
    have h := s.2
    rw [Fin.sum_univ_one] at h
    fin_cases i <;> simp [ExtSimplex.map, ExtSimplex.pushforward, h]
  have hc : ∀ (i : Fin 2) (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0),
      GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) (GraphInf.map (fun _ : Fin 1 => i) z) = z :=
    fun i z => Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
  obtain ⟨P, hPI, hPG⟩ := exists_turned (StableFrBdryTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) p)
    hΦ fun β z hz hz0 => by
      obtain rfl : β = 0 := Fin.fin_one_eq_zero β
      exact congrArg SignType.sign (congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
        v (Fin.last n)) (hw _ hz hz0 _ _))
  have hG : ∀ (i : Fin 2) z, z ∈ (StableFrBdryTuple.spatial (fun _ : Fin 1 => i) P).1.1.2 0 ↔
      (z.1, TotalSpace.mk' _ z.2.proj
        ((R (if i = 1 then 1 else 0, z.1.1.2.1)).symm z.2.snd)) ∈ p.1.1.2 0 := by
    intro i z
    show GraphInf.map (fun _ : Fin 1 => i) z ∈ P.1.1.2 0 ↔ _
    rw [hPG]
    constructor
    · rintro ⟨y, hy, hyz⟩
      have h1 := congrArg Prod.fst hyz
      change y.1 = (GraphInf.map (fun _ : Fin 1 => i) z).1 at h1
      have h2 := congrArg (fun w : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 1 =>
            (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd)) hyz
      change R (y.1.1.2.2.1 1, y.1.1.2.1) y.2.snd = z.2.snd at h2
      rw [h1] at h2
      change R ((ExtSimplex.map (fun _ : Fin 1 => i) z.1.1.2.2).1 1, z.1.1.2.1) y.2.snd =
        z.2.snd at h2
      rw [hs] at h2
      have h3 : (z.1, TotalSpace.mk' _ z.2.proj
          ((R (if i = 1 then 1 else 0, z.1.1.2.1)).symm z.2.snd)) =
          GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) y := by
        refine Prod.ext ((congrArg Prod.fst (hc i z)).symm.trans ?_)
          (TotalSpace.ext rfl (heq_of_eq ?_))
        · exact Prod.ext (Prod.ext (congrArg (fun w => w.1.1) h1).symm (Prod.ext
            (congrArg (fun w => w.1.2.1) h1).symm (Subsingleton.elim _ _)))
            (congrArg (fun w => w.2) h1).symm
        · exact (LinearEquiv.symm_apply_eq _).2 h2.symm
      exact h3 ▸ hy
    · intro h
      let e : FrameTotal (n + 1) := TotalSpace.mk' _ z.2.proj
        ((R (if i = 1 then 1 else 0, z.1.1.2.1)).symm z.2.snd)
      refine ⟨((GraphInf.map (fun _ : Fin 1 => i) z).1, e), ?_, ?_⟩
      · have h3 : GraphInf.map (fun _ : Fin 2 => (0 : Fin 1))
            ((GraphInf.map (fun _ : Fin 1 => i) z).1, e) = (z.1, e) :=
          Prod.ext (congrArg Prod.fst (hc i z) :) rfl
        show GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) _ ∈ p.1.1.2 0
        rw [h3]
        exact h
      · refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
        change R ((ExtSimplex.map (fun _ : Fin 1 => i) z.1.1.2.2).1 1, z.1.1.2.1) _ = z.2.snd
        rw [hs]
        exact LinearEquiv.apply_symm_apply _ _
  have hI : ∀ i : Fin 2, (StableFrBdryTuple.spatial (fun _ : Fin 1 => i) P).1.1.1 = p.1.1.1 := by
    intro i
    refine funext fun j => ?_
    have hj : P.1.1.1 j = (p.1.1.1 j).spatial fun _ : Fin 2 => (0 : Fin 1) := congrFun hPI j
    show (P.1.1.1 j).spatial _ = _
    rw [hj, ← IntSimplex.spatial_comp]
    have hf : ((fun _ : Fin 2 => (0 : Fin 1)) ∘ fun _ : Fin 1 => i) = id :=
      funext fun x => (Fin.fin_one_eq_zero x).symm
    exact (congrArg (fun f : Fin 1 → Fin 1 => (p.1.1.1 j).spatial f) hf).trans
      (IntSimplex.spatial_id _)
  refine ⟨StableFrBdryTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) P, SSet.π₀.sound (SSet.Edge.mk
    (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) P ?_ ?_), hI 1, fun z => ?_⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (hI 0) (funext fun β => Set.ext fun z => ?_)))
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    have hz : (R ((if (0 : Fin 2) = 1 then 1 else 0), z.1.1.2.1)).symm z.2.snd = z.2.snd :=
      (LinearEquiv.symm_apply_eq _).2 (h0 _ _).symm
    refine (hG 0 z).trans ?_
    rw [hz]
  · exact congrArg (fun f => StableFrBdryTuple.spatial f P) (funext fun j => by fin_cases j; rfl)
  · exact hG 1 z

/-- The rotation of `ℝ^(n+1)` through the angle `φ` in the plane of the coordinate `j` and the last
one. -/
def planeTurn (j : Fin n) (φ : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun f := WithLp.toLp 2 (Function.update (Function.update f j.castSucc
    (Real.cos φ * f j.castSucc + Real.sin φ * f (Fin.last n)))
      (Fin.last n) (Real.cos φ * f (Fin.last n) - Real.sin φ * f j.castSucc))
  invFun f := WithLp.toLp 2 (Function.update (Function.update f j.castSucc
    (Real.cos φ * f j.castSucc - Real.sin φ * f (Fin.last n)))
      (Fin.last n) (Real.cos φ * f (Fin.last n) + Real.sin φ * f j.castSucc))
  map_add' f g := by
    ext i
    rcases eq_or_ne i (Fin.last n) with rfl | h
    · simp; ring
    rcases eq_or_ne i j.castSucc with rfl | h'
    · simp [h]; ring
    · simp [h, h']
  map_smul' a f := by
    ext i
    rcases eq_or_ne i (Fin.last n) with rfl | h
    · simp; ring
    rcases eq_or_ne i j.castSucc with rfl | h'
    · simp [h]; ring
    · simp [h, h']
  left_inv f := by
    have hj : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    have hs := Real.sin_sq_add_cos_sq φ
    ext i
    rcases eq_or_ne i (Fin.last n) with rfl | h
    · simp [hj]
      linear_combination (f (Fin.last n)) * hs
    rcases eq_or_ne i j.castSucc with rfl | h'
    · simp [h]
      linear_combination (f j.castSucc) * hs
    · simp [h, h']
  right_inv f := by
    have hj : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    have hs := Real.sin_sq_add_cos_sq φ
    ext i
    rcases eq_or_ne i (Fin.last n) with rfl | h
    · simp [hj]
      linear_combination (f (Fin.last n)) * hs
    rcases eq_or_ne i j.castSucc with rfl | h'
    · simp [h]
      linear_combination (f j.castSucc) * hs
    · simp [h, h']

/-- Turning through the angle zero changes nothing. -/
theorem planeTurn_zero (j : Fin n) (f : EuclideanSpace ℝ (Fin (n + 1))) : planeTurn j 0 f = f := by
  ext i
  simp [planeTurn]

/-- The angle of a composite is the sum. -/
theorem planeTurn_planeTurn (j : Fin n) (φ ψ : ℝ) (f : EuclideanSpace ℝ (Fin (n + 1))) :
    planeTurn j φ (planeTurn j ψ f) = planeTurn j (φ + ψ) f := by
  have hj : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  ext i
  rcases eq_or_ne i (Fin.last n) with rfl | h
  · simp [planeTurn, hj, Real.sin_add, Real.cos_add]
    ring
  rcases eq_or_ne i j.castSucc with rfl | h'
  · simp [planeTurn, h, Real.sin_add, Real.cos_add]
    ring
  · simp [planeTurn, h, h']

/-- Turning back. -/
theorem planeTurn_symm (j : Fin n) (φ : ℝ) (f : EuclideanSpace ℝ (Fin (n + 1))) :
    (planeTurn j φ).symm f = planeTurn j (-φ) f :=
  (LinearEquiv.symm_apply_eq _).2 (by rw [planeTurn_planeTurn, add_neg_cancel, planeTurn_zero])

/-- Turning is continuous in the angle and the vector. -/
theorem continuous_planeTurn (j : Fin n) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => planeTurn j q.1 q.2 := by
  have h : ∀ i, Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => q.2 i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hθ := continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin (n + 1)))
  have hc := Real.continuous_cos.comp hθ
  have hs := Real.continuous_sin.comp hθ
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine Continuous.update (Continuous.update (continuous_pi h) _ ?_) _ ?_
  · exact (hc.mul (h _)).add (hs.mul (h _))
  · exact (hc.mul (h _)).sub (hs.mul (h _))

/-- Turning the framing of a bordism with free boundary, in the plane of the coordinate `j` and the
last one, through a continuous angle that vanishes along the free boundary does not change its
component. -/
theorem exists_π₀_mk_eq_planeTurn {K : Fin (n + 1) → SimplexCategory}
    (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (j : Fin n)
    {α : (Fin (n + 1) → ℝ) → ℝ} (hα : Continuous α)
    (h : ∀ z ∈ p.1.1.2 0, z.1.1.1 0 = 0 → α z.1.1.2.1 = 0) :
    ∃ p' : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      SSet.π₀.mk p = SSet.π₀.mk p' ∧ p'.1.1.1 = p.1.1.1 ∧
        ∀ z, z ∈ p'.1.1.2 0 ↔
          (z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (α z.1.1.2.1) z.2.snd)) ∈ p.1.1.2 0 := by
  have hc : Continuous fun q : (ℝ × (Fin (n + 1) → ℝ)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      (-(q.1.1 * α q.1.2), q.2) :=
    ((continuous_fst.comp continuous_fst).mul
      (hα.comp (continuous_snd.comp continuous_fst))).neg.prodMk continuous_snd
  have hR := (continuous_planeTurn j).comp hc
  obtain ⟨p', h1, h2, h3⟩ := exists_π₀_mk_eq_turned p
    (fun q => planeTurn j (-(q.1 * α q.2))) hR
    (fun t v => by rw [zero_mul, neg_zero, planeTurn_zero])
    fun z hz h0 u v => by rw [h z hz h0, mul_zero, neg_zero, planeTurn_zero]
  refine ⟨p', h1, h2, fun z => (h3 z).trans ?_⟩
  rw [planeTurn_symm, neg_neg, one_mul]

end FurtherTheory.FreeBoundary
