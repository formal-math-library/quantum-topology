/-
The multiplicities in the realisations of a family of walk rules are lower semicontinuous.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Juxtaposition
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.LowerSemicontinuity
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Realisation

/-!
# Multiplicities near a point

* `TubaWenzl.WalkFamily.Realisation.mult`: the dimension of the morphisms from the object of a
  vertex to the product of the objects of two.
* `TubaWenzl.WalkFamily.Realisation.atLevel_of_mult_ne_zero`: it lives at the sum of the degrees.
* `TubaWenzl.WalkFamily.Realisation.eventually_mult_le`: near a point the multiplicities in every
  realisation are at least those of a given realisation at the point.
-/

open scoped Topology

namespace TubaWenzl.WalkFamily

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe z w v u v' u'

variable {k : Type w} [Field k] [TopologicalSpace k] {G : Type z} [TopologicalSpace G]
  {F : ParamFamily k G} {W : WalkFamily F} {t : G} (R : W.Realisation.{z, w, v, u} t)

/-- The multiplicity of the object of `c` in the product of the objects of `a` and `b`. -/
noncomputable def Realisation.mult (a b c : W.V) : ℕ :=
  Module.finrank k (R.L c ⟶ R.L a ⊗ R.L b)

/-- An element through the idempotent of a vertex factors through its object, by a retraction
and a section if it is not zero. -/
theorem Realisation.exists_factor {n : ℕ} {a : W.V} (h : W.AtLevel n a)
    (x y : End (lpow R.X n)) :
    ∃ (s : lpow R.X n ⟶ R.L a) (i : R.L a ⟶ lpow R.X n),
      x * R.corners.unit n (W.vertex t a) * y = s ≫ i ∧
        (x * R.corners.unit n (W.vertex t a) * y ≠ 0 →
          (∃ s', s' ≫ s = 𝟙 (R.L a)) ∧ ∃ i', i ≫ i' = 𝟙 (R.L a)) := by
  obtain ⟨e⟩ := R.nonempty_iso_objAt h
  refine ⟨y ≫ R.corners.proj (h.vertex t) ≫ e.hom, e.inv ≫ R.corners.incl (h.vertex t) ≫ x,
    ?_, fun hne => ?_⟩
  · change y ≫ R.corners.unit n (W.vertex t a) ≫ x = _
    simp only [Category.assoc, e.hom_inv_id_assoc, R.corners.proj_incl_assoc]
  · obtain ⟨⟨w, hw⟩, -⟩ := R.corners.exists_inverse R.isNondegenerate (h.vertex t) hne
    have hid : R.corners.incl (h.vertex t) ≫ x ≫ w ≫ y ≫ R.corners.proj (h.vertex t) = 𝟙 _ := by
      have hw' : R.corners.unit n (W.vertex t a) ≫ (x ≫ w ≫ y) ≫
          R.corners.unit n (W.vertex t a) = R.corners.unit n (W.vertex t a) := hw
      have h2 := congrArg (fun f => R.corners.incl (h.vertex t) ≫ f ≫
        R.corners.proj (h.vertex t)) hw'
      simpa only [Category.assoc, R.corners.unit_proj, R.corners.incl_unit_assoc,
        R.corners.incl_proj] using h2
    refine ⟨⟨e.inv ≫ R.corners.incl (h.vertex t) ≫ x ≫ w, ?_⟩,
      ⟨w ≫ y ≫ R.corners.proj (h.vertex t) ≫ e.hom, ?_⟩⟩
    · simp only [Category.assoc, reassoc_of% hid, Iso.inv_hom_id]
    · simp only [Category.assoc, reassoc_of% hid, Iso.inv_hom_id]

/-- A morphism from the object of a vertex to a power of another level vanishes. -/
theorem Realisation.atLevel_of_hom_ne_zero {n : ℕ} {c : W.V} {f : R.L c ⟶ lpow R.X n}
    (hf : f ≠ 0) : W.AtLevel n c := by
  by_contra hc
  have := IsLocallyFinite.hasKernels k R.C
  refine hf ?_
  have key : ∀ x : End (lpow R.X n), x ∈ Submodule.span k
      {x | ∃ a, (W.rule t).AtLevel n a ∧ ∃ y z, x = y * R.corners.unit n a * z} →
        f ≫ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a', ha, y, z, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := (W.vertex t).surjective a'
      have ha' : W.AtLevel n a := by rw [AtLevel, ← W.deg_eq t]; exact ha
      obtain ⟨s, i, hsi, -⟩ := R.exists_factor ha' y z
      rw [hsi]
      have := R.simple_L c
      have := R.simple_L a
      have h0 : f ≫ s = 0 := by
        by_contra h0
        have := isIso_of_hom_simple h0
        exact hc (R.eq_of_iso ⟨asIso (f ≫ s)⟩ ▸ ha')
      rw [← Category.assoc, h0, zero_comp]
    | zero => exact comp_zero
    | add x y _ _ hx hy => exact (Preadditive.comp_add ..).trans (by rw [hx, hy, add_zero])
    | smul l x _ hx => exact (Linear.comp_smul ..).trans (by rw [hx, smul_zero])
  exact (Category.comp_id f).symm.trans (key _ (R.corners.one_mem_span n))

/-- The object of a vertex occurs only in products whose degrees sum to a level of it. -/
theorem Realisation.atLevel_of_mult_ne_zero {a b c : W.V} (h : R.mult a b c ≠ 0) :
    W.AtLevel (W.deg a + W.deg b) c := by
  by_contra hc
  refine h ?_
  have hz : ∀ f : R.L c ⟶ R.L a ⊗ R.L b, f = 0 := fun f => by
    set i := R.corners.incl (AtLevel.vertex (a := a) ⟨le_rfl, rfl⟩ t)
    set j := R.corners.incl (AtLevel.vertex (a := b) ⟨le_rfl, rfl⟩ t)
    have h0 : f ≫ (i ⊗ₘ j) ≫ (lpowAdd R.X (W.deg a) (W.deg b)).hom = 0 := by
      by_contra h0
      exact hc (R.atLevel_of_hom_ne_zero h0)
    have h1 := congrArg (fun g => g ≫ (lpowAdd R.X (W.deg a) (W.deg b)).inv ≫
      (R.corners.proj (AtLevel.vertex (a := a) ⟨le_rfl, rfl⟩ t) ⊗ₘ
        R.corners.proj (AtLevel.vertex (a := b) ⟨le_rfl, rfl⟩ t))) h0
    simpa [i, j] using h1
  have : Subsingleton (R.L c ⟶ R.L a ⊗ R.L b) := ⟨fun f g => by rw [hz f, hz g]⟩
  exact Module.finrank_zero_of_subsingleton

variable [IsTopologicalRing k] [ContinuousInv₀ k]

/-- At every level of a vertex some element isolates it in all models and is not zero in a given
one. -/
theorem exists_isolates_atLevel (M₀ : W.Model.{w, v, z} t) {n : ℕ} {b : W.V}
    (h : W.AtLevel n b) :
    ∃ x : F.BWM n, Isolates.{w, v} W n b x ∧ Isolates.{w, v'} W n b x ∧ M₀.eval x ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne (W.deg b) n with e | hne
    · exact exists_isolates M₀ n b e
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : W.AtLevel m b := ⟨by omega, by omega⟩
      obtain ⟨x, hx, hx', hne⟩ := ih m (by omega) hm
      refine ⟨_, hx.back hm, hx'.back hm, ?_⟩
      rw [Model.eval, map_mul, F.evalTower_incl, F.evalTower_incl, F.evalTower_eLast]
      exact Tower.incl_incl_mul_e_ne_zero M₀.isNondegenerate hne

variable [T1Space k]

/-- Near a point the multiplicities in every realisation are at least those in a given one at the
point. -/
theorem Realisation.eventually_mult_le (a b c : W.V) :
    ∀ᶠ s in 𝓝 t, ∀ S : W.Realisation.{z, w, v', u'} s, R.mult a b c ≤ S.mult a b c := by
  rcases eq_or_ne (R.mult a b c) 0 with h0 | h0
  · exact Filter.Eventually.of_forall fun s S => h0 ▸ Nat.zero_le _
  have hc := R.atLevel_of_mult_ne_zero h0
  set m := W.deg a
  set n := W.deg b
  obtain ⟨xa, hxa, hxa', hxa₀⟩ := exists_isolates.{w, v, v'} R.toModel m a rfl
  obtain ⟨xb, hxb, hxb', hxb₀⟩ := exists_isolates.{w, v, v'} R.toModel n b rfl
  obtain ⟨y, hy, hy', hy₀⟩ := exists_isolates_atLevel.{z, w, v, v'} R.toModel hc
  obtain ⟨Xa, Ya, ea⟩ := hxa t R.toModel
  obtain ⟨Xb, Yb, eb⟩ := hxb t R.toModel
  obtain ⟨Xc, Yc, ec⟩ := hy t R.toModel
  rw [ea] at hxa₀
  rw [eb] at hxb₀
  rw [ec] at hy₀
  obtain ⟨sa, ia, fa, ga⟩ := R.exists_factor (a := a) (n := m) ⟨le_rfl, rfl⟩ Xa Ya
  obtain ⟨sb, ib, fb, gb⟩ := R.exists_factor (a := b) (n := n) ⟨le_rfl, rfl⟩ Xb Yb
  obtain ⟨sc, ic, fc, gc⟩ := R.exists_factor hc Xc Yc
  obtain ⟨⟨sa', hsa⟩, ⟨ia', hia⟩⟩ := ga hxa₀
  obtain ⟨⟨sb', hsb⟩, ⟨ib', hib⟩⟩ := gb hxb₀
  obtain ⟨⟨sc', hsc⟩, ⟨ic', hic⟩⟩ := gc hy₀
  have : Module.Finite k (R.L c ⟶ R.L a ⊗ R.L b) := IsLocallyFinite.finite_hom _ _
  let bs := Module.finBasis k (R.L c ⟶ R.L a ⊗ R.L b)
  choose h hh using fun l => R.toModel.eval_surjective (m + n)
    (ic' ≫ bs l ≫ (sa' ⊗ₘ sb') ≫ (lpowAdd R.X m n).hom : End (lpow R.X (m + n)))
  have hind : LinearIndependent k fun l => R.toModel.eval
      (BWMAlgebra.incl F.rC F.dC (-F.etaC) (Nat.le_add_right m n) xa *
        BWMAlgebra.shift F.rC F.dC (-F.etaC) m xb * h l * y) := by
    let D : End (lpow R.X (m + n)) →ₗ[k] (R.L c ⟶ R.L a ⊗ R.L b) :=
      { toFun := fun f => sc' ≫ f ≫ (lpowAdd R.X m n).inv ≫ (ia' ⊗ₘ ib')
        map_add' := fun f g =>
          (congrArg (sc' ≫ ·) (Preadditive.add_comp _ _ _ f g _)).trans
            (Preadditive.comp_add _ _ _ _ _ _)
        map_smul' := fun l f =>
          (congrArg (sc' ≫ ·) (Linear.smul_comp _ _ _ l f _)).trans
            (Linear.comp_smul _ _ _ _ _ _) }
    refine LinearIndependent.of_comp D ?_
    convert bs.linearIndependent using 1
    funext l
    have e : R.toModel.eval (BWMAlgebra.incl F.rC F.dC (-F.etaC) (Nat.le_add_right m n) xa *
        BWMAlgebra.shift F.rC F.dC (-F.etaC) m xb * h l * y) =
        (sc ≫ ic) ≫ (ic' ≫ bs l ≫ (sa' ⊗ₘ sb') ≫ (lpowAdd R.X m n).hom) ≫
          juxt (sa ≫ ia) (sb ≫ ib) := by
      rw [← hh l, show sc ≫ ic = R.toModel.eval y from (fc.symm.trans ec.symm),
        show sa ≫ ia = R.toModel.eval xa from (fa.symm.trans ea.symm),
        show sb ≫ ib = R.toModel.eval xb from (fb.symm.trans eb.symm)]
      simp only [Model.eval, map_mul (F.evalTower R.toModel.tower (m + n))]
      rw [← map_mul (F.evalTower R.toModel.tower (m + n)),
        show R.toModel.tower = R.tower from rfl]
      erw [F.evalTower_incl_mul_shift R.isPowerTower]
      rfl
    change sc' ≫ _ ≫ _ ≫ _ = _
    refine (congrArg (fun f => sc' ≫ f ≫ _) e).trans ?_
    simp only [juxt, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hsc, reassoc_of% hic, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp [hsa, hsb, hia, hib]
  filter_upwards [eventually_linearIndependent.{w, v, v'} R.toModel _ hind] with s hs S
  obtain ⟨Xa', Ya', ea'⟩ := hxa' s S.toModel
  obtain ⟨Xb', Yb', eb'⟩ := hxb' s S.toModel
  obtain ⟨Xc', Yc', ec'⟩ := hy' s S.toModel
  obtain ⟨pa, qa, fa', -⟩ := S.exists_factor (a := a) (n := m) ⟨le_rfl, rfl⟩ Xa' Ya'
  obtain ⟨pb, qb, fb', -⟩ := S.exists_factor (a := b) (n := n) ⟨le_rfl, rfl⟩ Xb' Yb'
  obtain ⟨pc, qc, fc', -⟩ := S.exists_factor hc Xc' Yc'
  let Ψ : (S.L c ⟶ S.L a ⊗ S.L b) →ₗ[k] S.toModel.A (m + n) :=
    { toFun := fun f => pc ≫ f ≫ (qa ⊗ₘ qb) ≫ (lpowAdd S.X m n).hom
      map_add' := fun f g => by
        change _ = (_ : lpow S.X (m + n) ⟶ lpow S.X (m + n)) + _
        simp
      map_smul' := fun l f => by
        change _ = l • (_ : lpow S.X (m + n) ⟶ lpow S.X (m + n))
        simp }
  have hS : LinearIndependent k fun l => qc ≫ S.toModel.eval (h l) ≫
      (lpowAdd S.X m n).inv ≫ (pa ⊗ₘ pb) := by
    refine LinearIndependent.of_comp Ψ ?_
    convert hs S.toModel using 1
    funext l
    simp only [Function.comp_apply, Ψ, LinearMap.coe_mk]
    simp only [Model.eval, map_mul (F.evalTower S.toModel.tower (m + n))]
    rw [← map_mul (F.evalTower S.toModel.tower (m + n)),
      show S.toModel.tower = S.tower from rfl]
    erw [F.evalTower_incl_mul_shift S.isPowerTower]
    change _ = F.evalTower S.tower (m + n) y ≫ F.evalTower S.tower (m + n) (h l) ≫ juxt _ _
    rw [show F.evalTower S.tower (m + n) y = pc ≫ qc from ec'.trans fc',
      show F.evalTower S.tower m xa = pa ≫ qa from ea'.trans fa',
      show F.evalTower S.tower n xb = pb ≫ qb from eb'.trans fb']
    change pc ≫ (qc ≫ _ ≫ _ ≫ _) ≫ _ ≫ _ = _
    simp only [juxt, Category.assoc]
    erw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rfl
  have : Module.Finite k (S.L c ⟶ S.L a ⊗ S.L b) := IsLocallyFinite.finite_hom _ _
  simpa [Realisation.mult] using hS.fintype_card_le_finrank

end TubaWenzl.WalkFamily
