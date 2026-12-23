/-
The colour matrix of a slab foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsSquare

/-!
# The colour matrix of a slab foam

A slab foam from `Γ` to `Γ'`, with a foam between webs below it and one above, is a closed foam,
although it need not lie in space.  So its evaluation is a symmetric polynomial with integer
coefficients, and by the exchange rule it is the colour vector of the lower foam times a matrix
that depends on the slab foam alone times the colour covector of the upper one.

* `GlFoam.SlabFoam.transferWeight`: the number of a coloured slab foam, with
  `GlFoam.SlabFoam.colourWeight_stack_stack` and `GlFoam.SlabFoam.transferWeight_sq`.
* `GlFoam.SlabFoam.colourMatrix`: the colour matrix.
* `GlFoam.SlabFoam.algebraMap_integralValue_stack_stack`: vector times matrix times covector is a
  symmetric polynomial with integer coefficients.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {N : ℕ}

section Ends

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb}

/-- A colouring of a foam induces a colouring of its top web. -/
theorem isColouring_topPigments (F : SlabFoam Γ₀ Γ₁) (c : Colouring N F.toFoam) :
    Γ₁.IsColouring (F.topPigments c) := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
  have := isColouring_of_collar fan Γ₁.tail Γ₁.head (fun _ => Or.inl ⟨rfl, rfl⟩)
    (z := 1) (z' := 1 - ε) ((sub_lt_self _ hε.1).ne') hfan hcover c
  convert this using 1
  funext e
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := F.exists_topSide.choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (F.topSide_spec e').1
    have h₂ := (F.topSide_spec e').2.1
    rw [show F.topSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₁.tail e' = Γ₁.tail e at h₁'
    change Γ₁.head e' = Γ₁.head e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he').symm

/-- A colouring of a foam induces a colouring of its bottom web. -/
theorem isColouring_bottomPigments (F : SlabFoam Γ₀ Γ₁) (c : Colouring N F.toFoam) :
    Γ₀.IsColouring (F.bottomPigments c) := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.lower_collar
  have := isColouring_of_collar fan Γ₀.head Γ₀.tail (fun _ => Or.inr ⟨rfl, rfl⟩)
    (z := 0) (z' := ε) hε.1.ne hfan hcover c
  convert this using 1
  funext e
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ := hr 0
  have e₁ := hr 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  obtain ⟨e', he'⟩ := (exists_bottomSide F).choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  obtain rfl : e' = e := Γ₀.eq_of_ends (by
    have h₁ := (F.bottomSide_spec e').1
    have h₂ := (F.bottomSide_spec e').2.1
    rw [show F.bottomSide e' = (fan (e, 0), r) from he'.symm] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ₀.head e' = Γ₀.head e at h₁'
    change Γ₀.tail e' = Γ₀.tail e at h₂'
    rw [h₁', h₂'])
  exact congrArg c.pigments (congrArg Prod.fst he').symm

/-- A sum over the colourings of a stack is a sum over the pairs that agree in the middle, sorted
by the colouring of the middle. -/
theorem sum_stack_colouring {Γ₀ Γ₁ Γ₂ : PlaneWeb} {M : Type*} [AddCommMonoid M]
    (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)
    (f : Colouring N F.toFoam → Colouring N G.toFoam → M) :
    ∑ c : Colouring N (F.stack G).toFoam, f (F.lowerColouring G c) (F.upperColouring G c) =
      ∑ γ, ∑ x ∈ Finset.univ.filter (fun x => F.topPigments x = γ),
        ∑ y ∈ Finset.univ.filter (fun y => G.bottomPigments y = γ), f x y := by
  classical
  have hsub := Finset.sum_subtype (p := fun p : Colouring N F.toFoam × Colouring N G.toFoam =>
    F.topPigments p.1 = G.bottomPigments p.2) (F := inferInstance)
    (Finset.univ.filter fun p => F.topPigments p.1 = G.bottomPigments p.2) (by simp)
    (fun p => f p.1 p.2)
  rw [← (F.stackColouringEquiv G).sum_comp] at hsub
  refine hsub.symm.trans ?_
  rw [← Finset.sum_fiberwise _ (fun p => F.topPigments p.1)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_product']
  refine Finset.sum_congr ?_ fun p _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  exact ⟨fun hp => ⟨hp.2, hp.1.symm.trans hp.2⟩, fun hp => ⟨hp.1.trans hp.2.symm, hp.1⟩⟩

end Ends

variable {Γ Γ' : PlaneWeb}

/-- The parts of a glued colouring are the colourings that were glued. -/
theorem restrict_glueColouring {Γ₀ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ) (G : SlabFoam Γ Γ₂)
    (x : Colouring N F.toFoam) (y : Colouring N G.toFoam)
    (e : F.topPigments x = G.bottomPigments y) :
    F.lowerColouring G (F.glueColouring G x y e) = x ∧
      F.upperColouring G (F.glueColouring G x y e) = y :=
  Prod.ext_iff.1 (Subtype.ext_iff.1 ((F.stackColouringEquiv G).apply_symm_apply ⟨(x, y), e⟩))

/-- A foam between webs puts on its top web the same pigments as the slab foam that it is. -/
theorem topPigments_toSlab (F : FoamBetween Γ Γ') (c : Colouring N F.toFoam) :
    F.toSlab.topPigments c = F.topPigments c :=
  rfl

/-- A foam between webs puts on its bottom web the same pigments as the slab foam that it is. -/
theorem bottomPigments_toSlab (F : FoamBetween Γ Γ') (c : Colouring N F.toFoam) :
    F.toSlab.bottomPigments c = F.bottomPigments c :=
  rfl

open Classical in
/-- The number of a coloured slab foam: the weight with fillings below and above over their two
factors, and `0` where there are none. -/
noncomputable def transferWeight (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hf : FoamBetween.IsFillable (W.bottomPigments y) ∧
      FoamBetween.IsFillable (W.topPigments y) then
    let f := FoamBetween.filling _ hf.1
    let g := FoamBetween.filling _ hf.2
    ((f.1.toSlab.stack W).glueColouring g.2.1.toSlab
        (f.1.toSlab.glueColouring W (f.1.lowerColouring _ f.2.2.1) y f.2.2.2)
        (g.1.upperColouring _ g.2.2.1)
        (by
          erw [topPigments_stack, (restrict_glueColouring _ _ _ _ _).2]
          exact g.2.2.2.symm.trans (g.1.topPigments_lowerColouring _ _))).colourWeight /
      (FoamBetween.lowerWeight f.1 (f.1.lowerColouring _ f.2.2.1) *
        FoamBetween.upperWeight g.2.1 (g.1.upperColouring _ g.2.2.1))
  else 0

/-- **Factorisation.**  With fillable colourings at the two webs, the weight of a colouring of a
foam, a slab foam and a foam is the product of the three factors. -/
theorem colourWeight_stack_stack (F : FoamBetween PlaneWeb.empty Γ) (W : SlabFoam Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty)
    (c : Colouring N ((F.toSlab.stack W).stack G.toSlab).toFoam)
    (hb : FoamBetween.IsFillable
      (W.bottomPigments (F.toSlab.upperColouring W ((F.toSlab.stack W).lowerColouring G.toSlab c))))
    (ht : FoamBetween.IsFillable
      (W.topPigments (F.toSlab.upperColouring W ((F.toSlab.stack W).lowerColouring G.toSlab c)))) :
    c.colourWeight =
      FoamBetween.lowerWeight F
          (F.toSlab.lowerColouring W ((F.toSlab.stack W).lowerColouring G.toSlab c)) *
        transferWeight W
          (F.toSlab.upperColouring W ((F.toSlab.stack W).lowerColouring G.toSlab c)) *
        FoamBetween.upperWeight G ((F.toSlab.stack W).upperColouring G.toSlab c) := by
  set p := (F.toSlab.stack W).lowerColouring G.toSlab c with hp
  set x := F.toSlab.lowerColouring W p with hx
  set y := F.toSlab.upperColouring W p with hy
  set z := (F.toSlab.stack W).upperColouring G.toSlab c with hz
  have exy : F.topPigments x = W.bottomPigments y := F.toSlab.topPigments_lowerColouring W p
  have eyz : W.topPigments y = G.bottomPigments z := by
    have := (F.toSlab.stack W).topPigments_lowerColouring G.toSlab c
    rwa [topPigments_stack] at this
  rw [transferWeight, dif_pos ⟨hb, ht⟩]
  set f := FoamBetween.filling _ hb with hf
  set g := FoamBetween.filling _ ht with hg
  set fx := f.1.lowerColouring _ f.2.2.1 with hfx
  set fz := f.1.upperColouring _ f.2.2.1 with hfz
  set gx := g.1.lowerColouring _ g.2.2.1 with hgx
  set gz := g.1.upperColouring _ g.2.2.1 with hgz
  have efx : f.1.topPigments fx = W.bottomPigments y := f.2.2.2
  have egx : g.1.topPigments gx = W.topPigments y := g.2.2.2
  have efz : f.1.topPigments fx = f.2.1.bottomPigments fz := f.1.topPigments_lowerColouring _ _
  have egz : g.1.topPigments gx = g.2.1.bottomPigments gz := g.1.topPigments_lowerColouring _ _
  have eygz : W.topPigments y = g.2.1.bottomPigments gz := egx.symm.trans egz
  -- exchange in the plane of the upper web
  let d : Colouring N ((F.toSlab.stack W).stack g.2.1.toSlab).toFoam :=
    (F.toSlab.stack W).glueColouring g.2.1.toSlab p gz (by rw [topPigments_stack]; exact eygz)
  let d' : Colouring N (g.1.stack G).toFoam := g.1.glueColouring G gx z (egx.trans eyz)
  have k₁ : c.colourWeight * g.2.2.1.colourWeight = d.colourWeight * d'.colourWeight :=
    colourWeight_exchange (F := F.toSlab.stack W) (F' := g.1.toSlab) (G := G.toSlab)
      (G' := g.2.1.toSlab) (isClosed_of_empty _) (isClosed_of_empty _) (isClosed_of_empty _)
      (isClosed_of_empty _) (c := c) (c' := g.2.2.1) (d := d) (d' := d')
      (restrict_glueColouring _ _ _ _ _).1 (restrict_glueColouring _ _ _ _ _).2
      (FoamBetween.restrict_glueColouring _ _ _ _ _).1
      (FoamBetween.restrict_glueColouring _ _ _ _ _).2
  rw [FoamBetween.colourWeight_stack g.1 g.2.1 g.2.2.1,
    FoamBetween.colourWeight_stack g.1 G d',
    (FoamBetween.restrict_glueColouring _ _ _ _ _).1,
    (FoamBetween.restrict_glueColouring _ _ _ _ _).2] at k₁
  -- exchange in the plane of the lower web
  let q : Colouring N (W.stack g.2.1.toSlab).toFoam := W.glueColouring g.2.1.toSlab y gz eygz
  let e := (F.toSlab.stackAssoc W g.2.1.toSlab).colouringEquiv N d
  let d₀ : Colouring N ((f.1.toSlab.stack W).stack g.2.1.toSlab).toFoam :=
    (f.1.toSlab.stack W).glueColouring g.2.1.toSlab (f.1.toSlab.glueColouring W fx y efx) gz
      (by erw [topPigments_stack, (restrict_glueColouring _ _ _ _ _).2]; exact eygz)
  let e₀ := (f.1.toSlab.stackAssoc W g.2.1.toSlab).colouringEquiv N d₀
  obtain ⟨r₁, r₂, r₃, r₄⟩ := F.toSlab.restrict_stackAssoc W g.2.1.toSlab d
  obtain ⟨s₁, s₂, s₃, s₄⟩ := f.1.toSlab.restrict_stackAssoc W g.2.1.toSlab d₀
  have pd : (F.toSlab.stack W).lowerColouring g.2.1.toSlab d = p ∧
      (F.toSlab.stack W).upperColouring g.2.1.toSlab d = gz := restrict_glueColouring _ _ _ _ _
  have pd₀ : (f.1.toSlab.stack W).lowerColouring g.2.1.toSlab d₀ =
      f.1.toSlab.glueColouring W fx y efx ∧
      (f.1.toSlab.stack W).upperColouring g.2.1.toSlab d₀ = gz := restrict_glueColouring _ _ _ _ _
  rw [pd.1] at r₁ r₂
  rw [pd.2] at r₃
  erw [pd₀.1, (restrict_glueColouring _ _ _ _ _).1] at s₁
  erw [pd₀.1, (restrict_glueColouring _ _ _ _ _).2] at s₂
  rw [pd₀.2] at s₃
  have hq : ∀ u : Colouring N (W.stack g.2.1.toSlab).toFoam,
      W.lowerColouring g.2.1.toSlab u = y → W.upperColouring g.2.1.toSlab u = gz → u = q :=
    fun u h₁ h₂ => (W.stackColouringEquiv g.2.1.toSlab).injective (Subtype.ext (Prod.ext
      (h₁.trans (restrict_glueColouring W g.2.1.toSlab y gz eygz).1.symm)
      (h₂.trans (restrict_glueColouring W g.2.1.toSlab y gz eygz).2.symm)))
  let w : Colouring N (F.stack f.2.1).toFoam :=
    F.glueColouring f.2.1 x fz (exy.trans (efx.symm.trans efz))
  have k₂ : e.colourWeight * f.2.2.1.colourWeight = w.colourWeight * e₀.colourWeight :=
    colourWeight_exchange (F := F.toSlab) (F' := f.1.toSlab) (G := W.stack g.2.1.toSlab)
      (G' := f.2.1.toSlab) (isClosed_of_empty _) (isClosed_of_empty _) (isClosed_of_empty _)
      (isClosed_of_empty _) (c := e) (c' := f.2.2.1) (d := w) (d' := e₀)
      ((FoamBetween.restrict_glueColouring _ _ _ _ _).1.trans r₁.symm)
      (FoamBetween.restrict_glueColouring _ _ _ _ _).2 s₁
      ((hq _ s₂ s₃).trans (hq _ r₂ r₃).symm)
  rw [r₄, s₄, FoamBetween.colourWeight_stack f.1 f.2.1 f.2.2.1,
    FoamBetween.colourWeight_stack F f.2.1 w, (FoamBetween.restrict_glueColouring _ _ _ _ _).1,
    (FoamBetween.restrict_glueColouring _ _ _ _ _).2] at k₂
  have n₁ : FoamBetween.lowerWeight f.1 fx ≠ 0 :=
    (FoamBetween.lowerWeight_ne_zero_iff _ _).2 (efx.symm ▸ hb)
  have n₂ : FoamBetween.upperWeight f.2.1 fz ≠ 0 :=
    (FoamBetween.upperWeight_ne_zero_iff _ _).2 ((efz.symm.trans efx).symm ▸ hb)
  have n₃ : FoamBetween.lowerWeight g.1 gx ≠ 0 :=
    (FoamBetween.lowerWeight_ne_zero_iff _ _).2 (egx.symm ▸ ht)
  have n₄ : FoamBetween.upperWeight g.2.1 gz ≠ 0 :=
    (FoamBetween.upperWeight_ne_zero_iff _ _).2 (eygz ▸ ht)
  show c.colourWeight = FoamBetween.lowerWeight F x * (d₀.colourWeight /
    (FoamBetween.lowerWeight f.1 fx * FoamBetween.upperWeight g.2.1 gz)) *
      FoamBetween.upperWeight G z
  field_simp
  refine mul_right_cancel₀ (mul_ne_zero n₂ n₃) ?_
  linear_combination (FoamBetween.lowerWeight f.1 fx * FoamBetween.upperWeight f.2.1 fz) * k₁ +
    (FoamBetween.lowerWeight g.1 gx * FoamBetween.upperWeight G z) * k₂

open Classical in
/-- The colour matrix of a slab foam: for colourings of the two webs, the sum over the colourings
of the foam that induce them of numerator times transfer weight. -/
noncomputable def colourMatrix (N : ℕ) (W : SlabFoam Γ Γ') :
    Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
  fun γ γ' => ∑ y ∈ Finset.univ.filter (fun y : Colouring N W.toFoam =>
      W.bottomPigments y = γ ∧ W.topPigments y = γ'),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator y) * transferWeight W y

open Classical in
/-- **Evaluation.**  If the colourings of the two webs can be filled, the evaluation of a foam, a
slab foam and a foam is vector times matrix times covector. -/
theorem evaluation_stack_stack (F : FoamBetween PlaneWeb.empty Γ) (W : SlabFoam Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    ((F.toSlab.stack W).stack G.toSlab).evaluation N =
      Matrix.vecMul (FoamBetween.colourVector N F) (colourMatrix N W) ⬝ᵥ
        FoamBetween.colourCovector N G := by
  set ι := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  let a := fun x : Colouring N F.toFoam => ι (F.numerator x) * FoamBetween.lowerWeight F x
  let m := fun y : Colouring N W.toFoam => ι (W.numerator y) * transferWeight W y
  let b := fun z : Colouring N G.toFoam => ι (G.numerator z) * FoamBetween.upperWeight G z
  let P : Colouring N (F.toSlab.stack W).toFoam → FractionRing (MvPolynomial (Fin N) ℤ) :=
    fun p => a (F.toSlab.lowerColouring W p) * m (F.toSlab.upperColouring W p)
  have hsum : ((F.toSlab.stack W).stack G.toSlab).evaluation N =
      ∑ c : Colouring N ((F.toSlab.stack W).stack G.toSlab).toFoam,
        P ((F.toSlab.stack W).lowerColouring G.toSlab c) *
          b ((F.toSlab.stack W).upperColouring G.toSlab c) := by
    unfold DecoratedFoam.evaluation
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DecoratedFoam.colourValue_eq, numerator_stack, numerator_stack, map_mul, map_mul,
      colourWeight_stack_stack F W G c (hΓ _ (W.isColouring_bottomPigments _))
        (hΓ' _ (W.isColouring_topPigments _))]
    show _ = a _ * m _ * b _
    simp only [a, m, b]
    ring!
  rw [hsum, sum_stack_colouring (F.toSlab.stack W) G.toSlab fun p z => P p * b z, dotProduct]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [← Finset.sum_mul_sum]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [Finset.sum_filter]
  refine Eq.trans ?_ ((sum_stack_colouring F.toSlab W fun x y =>
    if W.topPigments y = γ' then a x * m y else 0).trans ?_)
  · exact Finset.sum_congr rfl fun p _ => by rw [topPigments_stack]
  · refine Finset.sum_congr rfl fun γ _ => ?_
    unfold FoamBetween.colourVector colourMatrix
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]

/-- Vector times matrix times covector is a symmetric polynomial with integer coefficients: the
evaluation of a closed foam. -/
theorem algebraMap_integralValue_stack_stack (F : FoamBetween PlaneWeb.empty Γ)
    (W : SlabFoam Γ Γ') (G : FoamBetween Γ' PlaneWeb.empty)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (((F.toSlab.stack W).stack G.toSlab).toDecoratedFoam.integralValue N).1 =
      Matrix.vecMul (FoamBetween.colourVector N F) (colourMatrix N W) ⬝ᵥ
        FoamBetween.colourCovector N G :=
  (DecoratedFoam.algebraMap_integralValue _ N (isClosed_of_empty _)).trans
    (evaluation_stack_stack F W G hΓ hΓ')

/-- A transfer weight does not vanish between fillable colourings. -/
theorem transferWeight_ne_zero (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) : transferWeight W y ≠ 0 := by
  rw [transferWeight, dif_pos ⟨hb, ht⟩]
  set f := FoamBetween.filling _ hb
  set g := FoamBetween.filling _ ht
  refine div_ne_zero (Colouring.colourWeight_ne_zero _) (mul_ne_zero ?_ ?_)
  · exact (FoamBetween.lowerWeight_ne_zero_iff _ _).2 (f.2.2.2.symm ▸ hb)
  · exact (FoamBetween.upperWeight_ne_zero_iff _ _).2
      ((g.2.2.2.symm.trans (g.1.topPigments_lowerColouring _ _)) ▸ ht)

/-- The square weight is multiplicative under stacking. -/
theorem squareWeight_stack {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)
    (c : Colouring N (F.stack G).toFoam) :
    c.squareWeight = (F.lowerColouring G c).squareWeight * (F.upperColouring G c).squareWeight := by
  classical
  unfold Colouring.squareWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)]
  have h := F.eulerChar_bichrome_stack G c p.1 p.2
  rw [PlaneWeb.eulerOf_bichrome (F.isColouring_topPigments (F.lowerColouring G c))] at h
  congr 1
  omega

/-- **The square of a transfer weight.** -/
theorem transferWeight_sq (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) :
    transferWeight W y ^ 2 * FoamBetween.webSquare (W.bottomPigments y) =
      y.squareWeight * FoamBetween.webSquare (W.topPigments y) := by
  obtain ⟨F, G₀, c₀, e₁⟩ := id hb
  obtain ⟨F₁, G, c₁, e₂⟩ := id ht
  set x := F.lowerColouring G₀ c₀ with hx
  set z := F₁.upperColouring G c₁ with hz
  have e₂' : W.topPigments y = G.bottomPigments z :=
    e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
  obtain ⟨hl, hr⟩ := restrict_glueColouring F.toSlab W x y e₁
  have e₃ : (F.toSlab.stack W).topPigments (F.toSlab.glueColouring W x y e₁) =
      G.toSlab.bottomPigments z := by
    rw [topPigments_stack, hr]
    exact e₂'
  obtain ⟨hl', hr'⟩ := restrict_glueColouring (F.toSlab.stack W) G.toSlab _ z e₃
  set c := (F.toSlab.stack W).glueColouring G.toSlab _ z e₃
  have k := colourWeight_stack_stack F W G c (by rw [hl', hr]; exact hb)
    (by rw [hl', hr]; exact ht)
  have q := c.colourWeight_sq (isClosed_of_empty _)
  rw [squareWeight_stack, squareWeight_stack, k, hl', hr', hl, hr] at q
  have k₁ := c₁.colourWeight_sq (FoamBetween.isClosed_stack F₁ G)
  rw [FoamBetween.colourWeight_stack, FoamBetween.squareWeight_stack, mul_pow,
    FoamBetween.lowerWeight_sq, e₂, ← hz] at k₁
  rw [mul_pow, mul_pow, FoamBetween.lowerWeight_sq, show F.topPigments x = W.bottomPigments y
    from e₁] at q
  have n₁ : FoamBetween.upperWeight G z ≠ 0 :=
    (FoamBetween.upperWeight_ne_zero_iff _ _).2 (e₂' ▸ ht)
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Colouring.squareWeight_ne_zero x)
    (Colouring.squareWeight_ne_zero (F₁.lowerColouring G c₁))) (pow_ne_zero 2 n₁)) ?_
  linear_combination (F₁.lowerColouring G c₁).squareWeight * q -
    x.squareWeight * y.squareWeight * k₁

/-- The weight of a foam, two slab foams and a foam, the first two stacked and the last two. -/
theorem colourWeight_stack_pair {Γ'' : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (W : SlabFoam Γ Γ') (W' : SlabFoam Γ' Γ'') (G : FoamBetween Γ'' PlaneWeb.empty)
    (x : Colouring N F.toFoam) (y : Colouring N W.toFoam) (y' : Colouring N W'.toFoam)
    (z : Colouring N G.toFoam) (e₁ : F.toSlab.topPigments x = W.bottomPigments y)
    (e₂ : W'.topPigments y' = G.toSlab.bottomPigments z)
    (e : (F.toSlab.stack W).topPigments (F.toSlab.glueColouring W x y e₁) =
      (W'.stack G.toSlab).bottomPigments (W'.glueColouring G.toSlab y' z e₂))
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (hm : FoamBetween.IsFillable (W.topPigments y))
    (ht : FoamBetween.IsFillable (W'.topPigments y')) :
    ((F.toSlab.stack W).glueColouring (W'.stack G.toSlab) _ _ e).colourWeight =
      FoamBetween.lowerWeight F x * (transferWeight W y * transferWeight W' y') *
        FoamBetween.upperWeight G z := by
  obtain ⟨F₁, G₁, c₁, hm'⟩ := id hm
  set u := F₁.lowerColouring G₁ c₁
  set v := F₁.upperColouring G₁ c₁
  obtain ⟨ha, hb₁⟩ := restrict_glueColouring F.toSlab W x y e₁
  obtain ⟨hc, hd⟩ := restrict_glueColouring W' G.toSlab y' z e₂
  have emid : W.topPigments y = W'.bottomPigments y' := by
    rwa [topPigments_stack, bottomPigments_stack, hb₁, hc] at e
  have ev : W.topPigments y = G₁.bottomPigments v :=
    hm'.symm.trans (F₁.topPigments_lowerColouring G₁ c₁)
  have eu : F₁.toSlab.topPigments u = W'.bottomPigments y' := hm'.trans emid
  -- the left half with the upper filling, the lower filling with the right half
  have e₃ : (F.toSlab.stack W).topPigments (F.toSlab.glueColouring W x y e₁) =
      G₁.toSlab.bottomPigments v := by
    rw [topPigments_stack, hb₁]
    exact ev
  have e₄ : F₁.toSlab.topPigments u =
      (W'.stack G.toSlab).bottomPigments (W'.glueColouring G.toSlab y' z e₂) := by
    rw [bottomPigments_stack, hc]
    exact eu
  obtain ⟨ga, gb⟩ := restrict_glueColouring (F.toSlab.stack W) (W'.stack G.toSlab) _ _ e
  obtain ⟨da, db⟩ := restrict_glueColouring (F.toSlab.stack W) G₁.toSlab _ v e₃
  obtain ⟨da', db'⟩ := restrict_glueColouring F₁.toSlab (W'.stack G.toSlab) u _ e₄
  set c := (F.toSlab.stack W).glueColouring (W'.stack G.toSlab) _ _ e
  set d := (F.toSlab.stack W).glueColouring G₁.toSlab _ v e₃
  set d' := F₁.toSlab.glueColouring (W'.stack G.toSlab) u _ e₄
  have k : c.colourWeight * c₁.colourWeight = d.colourWeight * d'.colourWeight :=
    colourWeight_exchange (F := F.toSlab.stack W) (F' := F₁.toSlab) (G := W'.stack G.toSlab)
      (G' := G₁.toSlab) (isClosed_of_empty _) (isClosed_of_empty _) (isClosed_of_empty _)
      (isClosed_of_empty _) (c := c) (c' := c₁) (d := d) (d' := d')
      (da.trans ga.symm) db da' (db'.trans gb.symm)
  -- bracket the second exchanged stack the other way
  set d₂ := (F₁.toSlab.stack W').glueColouring G.toSlab (F₁.toSlab.glueColouring W' u y' eu) z
    (by rw [topPigments_stack, (restrict_glueColouring _ _ _ _ eu).2]; exact e₂)
  obtain ⟨fa, fb⟩ := restrict_glueColouring F₁.toSlab W' u y' eu
  obtain ⟨la, lb⟩ := restrict_glueColouring (F₁.toSlab.stack W') G.toSlab _ z
    (show (F₁.toSlab.stack W').topPigments (F₁.toSlab.glueColouring W' u y' eu) = _ by
      rw [topPigments_stack, fb]; exact e₂)
  obtain ⟨r₁, r₂, r₃, r₄⟩ := F₁.toSlab.restrict_stackAssoc W' G.toSlab d₂
  rw [la, fa] at r₁
  rw [la, fb] at r₂
  rw [lb] at r₃
  have hd' : (F₁.toSlab.stackAssoc W' G.toSlab).colouringEquiv N d₂ = d' :=
    (F₁.toSlab.stackColouringEquiv (W'.stack G.toSlab)).injective (Subtype.ext (Prod.ext
      (r₁.trans da'.symm) (((W'.stackColouringEquiv G.toSlab).injective (Subtype.ext (Prod.ext
        (r₂.trans hc.symm) (r₃.trans hd.symm)))).trans db'.symm)))
  rw [← hd', r₄, colourWeight_stack_stack F₁ W' G d₂ (by rw [la, fb]; exact emid ▸ hm)
      (by rw [la, fb]; exact ht),
    colourWeight_stack_stack F W G₁ d (by rw [da, hb₁]; exact hb) (by rw [da, hb₁]; exact hm),
    la, lb, fa, fb, da, db, ha, hb₁, FoamBetween.colourWeight_stack] at k
  have n : FoamBetween.lowerWeight F₁ u * FoamBetween.upperWeight G₁ v ≠ 0 :=
    mul_ne_zero ((FoamBetween.lowerWeight_ne_zero_iff _ _).2 (hm'.symm ▸ hm))
      ((FoamBetween.upperWeight_ne_zero_iff _ _).2 (ev ▸ hm))
  refine mul_right_cancel₀ n ?_
  linear_combination k

/-- The transfer weight of a foam between webs is its transfer weight as a slab foam. -/
theorem transferWeight_toSlab (W : FoamBetween Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) :
    transferWeight W.toSlab y = FoamBetween.transferWeight W y := by
  obtain ⟨F, G₀, c₀, e₁⟩ := id hb
  obtain ⟨F₁, G, c₁, e₂⟩ := id ht
  set x := F.lowerColouring G₀ c₀
  set z := F₁.upperColouring G c₁
  have e₂' : W.topPigments y = G.bottomPigments z :=
    e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
  obtain ⟨hl, hr⟩ := FoamBetween.restrict_glueColouring F W x y e₁
  have e₃ : (F.stack W).topPigments (F.glueColouring W x y e₁) = G.bottomPigments z := by
    rw [FoamBetween.topPigments_stack, hr]
    exact e₂'
  obtain ⟨hl', hr'⟩ := FoamBetween.restrict_glueColouring (F.stack W) G _ z e₃
  set c := (F.stack W).glueColouring G _ z e₃
  have k := FoamBetween.colourWeight_stack (F.stack W) G c
  rw [hl', hr', FoamBetween.lowerWeight_stack, hl, hr] at k
  have ax : F.toSlab.lowerColouring W.toSlab ((F.toSlab.stack W.toSlab).lowerColouring G.toSlab c) =
      x := (congrArg (F.lowerColouring W) hl').trans hl
  have ay : F.toSlab.upperColouring W.toSlab ((F.toSlab.stack W.toSlab).lowerColouring G.toSlab c) =
      y := (congrArg (F.upperColouring W) hl').trans hr
  have az : (F.toSlab.stack W.toSlab).upperColouring G.toSlab c = z := hr'
  have k' := colourWeight_stack_stack F W.toSlab G c (by rw [ay]; exact hb) (by rw [ay]; exact ht)
  rw [ax, ay, az] at k'
  erw [k] at k'
  exact (mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff F x).2
    ((show F.topPigments x = W.bottomPigments y from e₁).symm ▸ hb))
    (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2 (e₂' ▸ ht)) k')).symm

end SlabFoam

end GlFoam
