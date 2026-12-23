/-
Structures that are products on tuples made of a tuple of a piece and a tuple of separated points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegular

/-!
# Products on blocks of tuples

Let `e` identify an open set of a surface with one of `S'`.  A tuple there and `m` further points
make a tuple of `S'`, and structures are a product over a set of tuples of further points when
the derivative of this gluing carries `J` and multiplication by `i` to them.  Such structures are
determined there, exist without further points, and one more split point keeps them.

## Main definitions

* `FloerTheory.BorderedUniqueness.gluePair`: a tuple with further points.
* `FloerTheory.BorderedUniqueness.IsProductOn`: structures that are products.

## Main results

* `FloerTheory.BorderedUniqueness.IsProductOn.apply_eq`: they are determined.
* `FloerTheory.BorderedUniqueness.IsProductOn.appendPoint`: one more point.
-/

open Set SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d m : ℕ}

/-- The images of the points of the first tuple together with the points of the second. -/
def gluePair (e : OpenPartialHomeomorph S S')
    (q : SymmetricProductSpace S d × SymmetricProductSpace S' m) :
    SymmetricProductSpace S' (d + m) :=
  Stab.appendTuple (Stab.mapPoints d e q.1, q.2)

/-- The points of such a tuple. -/
theorem points_gluePair (e : OpenPartialHomeomorph S S')
    (q : SymmetricProductSpace S d × SymmetricProductSpace S' m) :
    points (gluePair e q) = (points q.1).map e + points q.2 := by
  rw [gluePair, Stab.points_appendTuple]
  rfl

/-- Gluing the images of ordered tuples is the image of their concatenation. -/
theorem gluePair_mk (e : OpenPartialHomeomorph S S') (r : Fin d → S) (l : Fin m → S') :
    gluePair e (mk r, mk l) = mk (Fin.append (e ∘ r) l) := by
  rw [gluePair, show Stab.mapPoints d e (mk r) = SymmetricProductSpace.map e (mk r) from rfl,
    map_mk, Stab.appendTuple_mk]

/-- A further point may be added last or among the further points. -/
theorem gluePair_appendPoint (e : OpenPartialHomeomorph S S') (x : SymmetricProductSpace S d)
    (q : SymmetricProductSpace S' m) (c : S') :
    gluePair e (x, appendPoint (q, c)) = appendPoint (gluePair e (x, q), c) := by
  refine SymmetricProductSpace.ext ?_
  simp only [points_gluePair, points_appendPoint, Multiset.add_cons]

/-- Tori of blocks consist of the unions. -/
theorem torus_append {n : ℕ} (a : Fin d → Set S') (A : Fin n → Set S') :
    torus (Fin.append a A) = Stab.appendTuple '' (torus a ×ˢ torus A) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(mk fun i => p (Fin.castAdd n i), mk fun i => p (Fin.natAdd d i)),
      ⟨⟨_, fun i => by simpa using hp (Fin.castAdd n i), rfl⟩,
        ⟨_, fun i => by simpa using hp (Fin.natAdd d i), rfl⟩⟩, ?_⟩
    rw [Stab.appendTuple_mk, Fin.append_castAdd_natAdd]
  · rintro ⟨⟨-, -⟩, ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, rfl⟩
    exact ⟨Fin.append p q, Fin.addCases (fun i => by simpa using hp i)
      (fun i => by simpa using hq i), (Stab.appendTuple_mk p q).symm⟩

/-- The torus of a family with one more circle consists of the tuples with one more point. -/
theorem torus_cons_eq_image (a : Fin d → Set S') (A : Set S') :
    torus (Fin.cons A a : Fin (d + 1) → Set S') = appendPoint '' (torus a ×ˢ A) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(mk (Fin.tail p), p 0), ⟨⟨_, fun i => by simpa [Fin.tail_def] using hp i.succ, rfl⟩,
      by simpa using hp 0⟩, by rw [appendPoint_mk, Fin.cons_self_tail]⟩
  · rintro ⟨⟨-, c⟩, ⟨⟨p, hp, rfl⟩, hc⟩, rfl⟩
    exact ⟨Fin.cons c p, Fin.cases (by simpa using hc) (fun i => by simpa using hp i),
      (appendPoint_mk p c).symm⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S] [Nonempty S']

/-- The structures `J'` are the product of `J` with multiplication by `i` at the tuples of a
tuple of points of the domain of `e` and a tuple of `B`. -/
def IsProductOn (e : OpenPartialHomeomorph S S') (B : Set (SymmetricProductSpace S' m))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin (d + m) → ℂ) (SymmetricProductSpace S' (d + m))) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : SymmetricProductSpace S d × SymmetricProductSpace S' m,
    (∀ x ∈ points q.1, x ∈ e.source) → q.2 ∈ B → ∀ (v : Fin d → ℂ) (τ : Fin m → ℂ),
      J' s (gluePair e q) (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ))
          𝓘(ℝ, Fin (d + m) → ℂ) (gluePair e) q ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) (gluePair e) q
          ((J s q.1 v, Complex.I • τ) : (Fin d → ℂ) × (Fin m → ℂ))

variable {e : OpenPartialHomeomorph S S'} {W : Set S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hW : IsOpen W) (hd : Disjoint e.target W)

include he hes hW hd in
/-- Gluing is differentiable with bijective derivative on the blocks. -/
theorem hasMFDerivAt_gluePair {q : SymmetricProductSpace S d × SymmetricProductSpace S' m}
    (h₁ : ∀ x ∈ points q.1, x ∈ e.source) (h₂ : ∀ x ∈ points q.2, x ∈ W) :
    MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
        (gluePair e) q ∧
      Function.Bijective (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ))
        𝓘(ℝ, Fin (d + m) → ℂ) (gluePair e) q) := by
  set Ψ := Stab.blockChart (a := d) (b := m) e.open_target hW hd
  have hΨ : Ψ.MDifferentiable ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ))
      𝓘(ℝ, Fin (d + m) → ℂ) :=
    ⟨(Stab.contMDiffOn_blockChart_real e.open_target hW hd).mdifferentiableOn (by simp),
      (Stab.contMDiffOn_blockChart_symm_real e.open_target hW hd).mdifferentiableOn (by simp)⟩
  have hm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Stab.mapPoints d e) q.1 :=
    ((Stab.contMDiffOn_mapPoints_real he hes).contMDiffAt
      ((Stab.mapPoints d e).open_source.mem_nhds h₁)).mdifferentiableAt (by simp)
  have hmem : (Stab.mapPoints d e q.1, q.2) ∈ Ψ.source :=
    (Stab.mem_blockChart_source e.open_target hW hd).2
      ⟨fun x hx => (Stab.mapPoints d e).map_source h₁ x hx, h₂⟩
  have hp : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ))
      ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) (Prod.map (Stab.mapPoints d e) id) q
      ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Stab.mapPoints d e) q.1).prodMap
        (ContinuousLinearMap.id ℝ (Fin m → ℂ))) :=
    mfderiv_id (I := 𝓘(ℝ, Fin m → ℂ)) (x := q.2) ▸
      hm.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, Fin m → ℂ)) q.2)
  have hh := HasMFDerivAt.comp q (hΨ.mdifferentiableAt hmem).hasMFDerivAt hp
  refine ⟨hh.mdifferentiableAt, ?_⟩
  rw [show gluePair (d := d) (m := m) e = Ψ ∘ Prod.map (Stab.mapPoints d e) id from rfl, hh.mfderiv]
  exact (hΨ.mfderiv_bijective hmem).comp
    ((Stab.bijective_mfderiv_mapPoints he hes h₁).prodMap Function.bijective_id)

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {B : Set (SymmetricProductSpace S' m)}

include he hes hW hd in
/-- Structures that are products are determined on the block. -/
theorem IsProductOn.apply_eq
    {J₁ J₂ : EndomorphismPath 𝓘(ℝ, Fin (d + m) → ℂ) (SymmetricProductSpace S' (d + m))}
    (h₁ : IsProductOn e B J J₁) (h₂ : IsProductOn e B J J₂) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : SymmetricProductSpace S d × SymmetricProductSpace S' m}
    (hq₁ : ∀ x ∈ points q.1, x ∈ e.source) (hq₂ : q.2 ∈ B) (hB : ∀ x ∈ points q.2, x ∈ W) :
    J₁ s (gluePair e q) = J₂ s (gluePair e q) := by
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨⟨v, τ⟩, rfl⟩ := (hasMFDerivAt_gluePair he hes hW hd hq₁ hB).2.2 z
  exact (h₁ s hs q hq₁ hq₂ v τ).trans (h₂ s hs q hq₁ hq₂ v τ).symm

variable {W₀ U : Set S'} (hU : IsOpen U) {B' : Set (SymmetricProductSpace S' (m + 1))}
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin (d + m) → ℂ) (SymmetricProductSpace S' (d + m))}
  {J₂ : EndomorphismPath 𝓘(ℝ, Fin (d + (m + 1)) → ℂ) (SymmetricProductSpace S' (d + (m + 1)))}

include he hes hW hd hU in
/-- **One more point.**  A split point outside the block keeps a product. -/
theorem IsProductOn.appendPoint (h : IsProductOn e B J J₁) (hW₀ : IsOpen W₀)
    (hd₀ : Disjoint e.target W₀) (hWW : Disjoint W W₀)
    (heU : e.target ⊆ U) (hWU : W ⊆ U) (hBW : ∀ q ∈ B, ∀ x ∈ points q, x ∈ W)
    (hB' : ∀ q' ∈ B', ∃ q ∈ B, ∃ c ∈ W₀, FloerAnalysis.appendPoint (q, c) = q')
    (hsplit : Stab.IsSplit (OpenPartialHomeomorph.ofSet U hU) W₀ (fun s _ => J₁ s) J₂) :
    IsProductOn e B' J J₂ := by
  rintro s hs ⟨x, q'⟩ hx hq' v τ'
  obtain ⟨q, hq, c, hc, rfl⟩ := hB' q' hq'
  have hqW := hBW q hq
  have hnot : c ∉ points q := fun h' => disjoint_left.1 hWW (hqW c h') hc
  have hWW₀ : Disjoint e.target (W ∪ W₀) := disjoint_union_right.2 ⟨hd, hd₀⟩
  have hq'W : ∀ r ∈ points (FloerAnalysis.appendPoint (q, c)), r ∈ W ∪ W₀ := fun r hr => by
    rw [points_appendPoint, Multiset.mem_cons] at hr
    exact hr.elim (fun h' => Or.inr (h' ▸ hc)) fun h' => Or.inl (hqW r h')
  obtain ⟨⟨τ, t⟩, rfl⟩ :=
    (bijective_mfderiv_appendPoint_real (p := (q, c)) hnot).2 τ'
  -- the two ways to glue
  have hid : ∀ (p : SymmetricProductSpace S' (d + m) × S'),
      Stab.gluePoint (OpenPartialHomeomorph.ofSet U hU) p = FloerAnalysis.appendPoint p :=
    fun p => congrArg (fun z => FloerAnalysis.appendPoint (z, p.2))
      (SymmetricProductSpace.map_id' p.1)
  have hP : (gluePair e (x, q), c) ∈
      Stab.piece (d + m) (OpenPartialHomeomorph.ofSet U hU) W₀ := ⟨fun r hr => by
    rw [points_gluePair, Multiset.mem_add, Multiset.mem_map] at hr
    rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
    exacts [heU (e.map_source (hx r₀ hr₀)), hWU (hqW r hr)], hc⟩
  set D := mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
    (gluePair e) (x, q) with hD
  set E := mfderiv ((𝓘(ℝ, Fin (d + m) → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + m + 1) → ℂ)
    (Stab.gluePoint (OpenPartialHomeomorph.ofSet U hU)) (gluePair e (x, q), c)
  set A := mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (m + 1) → ℂ)
    (FloerAnalysis.appendPoint) (q, c)
  set D' := mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin (m + 1) → ℂ))
    𝓘(ℝ, Fin (d + (m + 1)) → ℂ) (gluePair e) (x, FloerAnalysis.appendPoint (q, c))
  -- the chain rule for the two composites
  have key : ∀ (v : Fin d → ℂ) (τ : Fin m → ℂ) (t : ℂ),
      D' ((v, A ((τ, t) : (Fin m → ℂ) × ℂ)) : (Fin d → ℂ) × (Fin (m + 1) → ℂ)) =
        E ((D ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ)), t) : (Fin (d + m) → ℂ) × ℂ) := by
    intro v τ t
    have h1 := ((contMDiffAt_appendPoint_real (q, c)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hf : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin (m + 1) → ℂ))
        (Prod.map id (FloerAnalysis.appendPoint (S := S') (d := m))) (x, (q, c))
        ((ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap A) :=
      mfderiv_id (I := 𝓘(ℝ, Fin d → ℂ)) (x := x) ▸
        (hasMFDerivAt_id (I := 𝓘(ℝ, Fin d → ℂ)) x).prodMap (p := (x, (q, c))) h1
    have hF := HasMFDerivAt.comp (x, (q, c))
      (hasMFDerivAt_gluePair he hes (hW.union hW₀) hWW₀
        (q := (x, FloerAnalysis.appendPoint (q, c))) hx hq'W).1.hasMFDerivAt hf
    have hpr : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ))
        (fun z : SymmetricProductSpace S d × SymmetricProductSpace S' m × S' => (z.1, z.2.1))
        (x, (q, c)) ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin m → ℂ) × ℂ)).prod
          ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp
            (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin m → ℂ) × ℂ)))) :=
      (hasMFDerivAt_fst (x, (q, c))).prodMk
        ((hasMFDerivAt_fst (q, c)).comp (x, (q, c)) (hasMFDerivAt_snd (x, (q, c))))
    have hG₁ := HasMFDerivAt.comp (x, (q, c))
      (hasMFDerivAt_gluePair he hes hW hd (q := (x, q)) hx hqW).1.hasMFDerivAt hpr
    have hG₂ : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)))
        𝓘(ℝ, ℂ) (fun z : SymmetricProductSpace S d × SymmetricProductSpace S' m × S' => z.2.2)
        (x, (q, c)) ((ContinuousLinearMap.snd ℝ (Fin m → ℂ) ℂ).comp
            (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin m → ℂ) × ℂ))) :=
      (hasMFDerivAt_snd (q, c)).comp (x, (q, c)) (hasMFDerivAt_snd (x, (q, c)))
    have hG := HasMFDerivAt.comp (x, (q, c))
      ((Stab.contMDiffAt_gluePoint contMDiffOn_id contMDiffOn_id hP).mdifferentiableAt
        (by simp)).hasMFDerivAt (hG₁.prodMk hG₂)
    have hfun : (gluePair e ∘ Prod.map id (FloerAnalysis.appendPoint (S := S') (d := m)) :
        SymmetricProductSpace S d × SymmetricProductSpace S' m × S' →
          SymmetricProductSpace S' (d + (m + 1))) =
        Stab.gluePoint (OpenPartialHomeomorph.ofSet U hU) ∘
          fun z : SymmetricProductSpace S d × SymmetricProductSpace S' m × S' =>
            (gluePair e (z.1, z.2.1), z.2.2) :=
      funext fun z => (gluePair_appendPoint e z.1 z.2.1 z.2.2).trans (hid _).symm
    rw [hfun] at hF
    exact congrArg (fun L : ((Fin d → ℂ) × ((Fin m → ℂ) × ℂ)) →L[ℝ] (Fin (d + m + 1) → ℂ) =>
      L (v, (τ, t))) (hasMFDerivAt_unique hF hG)
  show J₂ s (gluePair e (x, FloerAnalysis.appendPoint (q, c)))
    (D' ((v, A ((τ, t) : (Fin m → ℂ) × ℂ)) : (Fin d → ℂ) × (Fin (m + 1) → ℂ))) =
    D' ((J s x v, Complex.I • (show Fin (m + 1) → ℂ from A ((τ, t) : (Fin m → ℂ) × ℂ))) :
      (Fin d → ℂ) × (Fin (m + 1) → ℂ))
  erw [← mfderiv_appendPoint_real_smul_I (q, c) τ t, key, key, gluePair_appendPoint, ← hid]
  refine (hsplit s hs _ hP (D ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ))) t).trans ?_
  exact congrArg (fun z => E ((z, Complex.I * t) : (Fin (d + m) → ℂ) × ℂ))
    (h s hs (x, q) hx hq v τ)

end FloerTheory.BorderedUniqueness

end
