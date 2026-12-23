/-
Every tubed section of a closed oriented 4-manifold with a free zero surface has a cap.
-/
import Canon.Lemmas.Duality.OrientationGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.RootFilling
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.TubeOrientation

/-!
# The capped manifold

The tube of a section is replaced by the product of an equivariant filling of the zero surface
with the circle: the points with nonzero value and this product are glued along the angle, the
radius and the point of the surface.

## Main results

* `AlgebraicTopology.TubedSection.exists_cap`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

/-- A composite of maps which carry orientations carries them. -/
theorem mapsOrientation_comp_of_mapsOrientation {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {n : ℕ} {OA : singularChain A n → A → Prop}
    {OB : singularChain B n → B → Prop} {OC : singularChain C n → C → Prop} {f : C(A, B)}
    {g : C(B, C)} (hf : MapsOrientation f OA OB) (hg : MapsOrientation g OB OC) :
    MapsOrientation (g.comp f) OA OC := fun z x hz => by
  rw [singularChainPush_comp]
  exact hg _ _ (hf z x hz)

/-- Two open embeddings of one nonempty space are the two sides of a gluing. -/
theorem exists_openGluing_of_isOpenEmbedding {X A B : Type} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [Nonempty X] {a : X → A} {b : X → B}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    ∃ D : Manifold.OpenGluing A B, (D.U : Set A) = range a ∧ (D.V : Set B) = range b ∧
      (∀ x, D.σ (a x) = b x) ∧ ∀ x, D.τ (b x) = a x := by
  let ea := ha.toOpenPartialHomeomorph a
  let eb := hb.toOpenPartialHomeomorph b
  have hea : ∀ x, ea.symm (a x) = x := fun x => ea.left_inv (mem_univ x)
  have heb : ∀ x, eb.symm (b x) = x := fun x => eb.left_inv (mem_univ x)
  refine ⟨{
    U := ⟨range a, ha.isOpen_range⟩
    V := ⟨range b, hb.isOpen_range⟩
    σ := b ∘ ea.symm
    τ := a ∘ eb.symm
    σ_mem := fun x _ => mem_range_self _
    τ_mem := fun y _ => mem_range_self _
    τ_σ := ?_
    σ_τ := ?_
    continuousOn_σ := ?_
    continuousOn_τ := ?_ }, rfl, rfl, fun x => congrArg b (hea x), fun x => congrArg a (heb x)⟩
  · rintro _ ⟨x, rfl⟩
    simp only [comp_apply, hea, heb]
  · rintro _ ⟨x, rfl⟩
    simp only [comp_apply, hea, heb]
  · refine hb.continuous.comp_continuousOn (ea.continuousOn_symm.mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  · refine ha.continuous.comp_continuousOn (eb.continuousOn_symm.mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩

namespace TubedSection

variable {G : Type} [CommGroup G] {χ : G →* Circle} {M : Type} [TopologicalSpace M]
  [MulAction G M] {F : Type} [TopologicalSpace F] [MulAction G F] (S : TubedSection χ M F)

/-- The phase at a point of the tube is its angle. -/
theorem phase_polar (x : F) (r : Ioo (0 : ℝ) 1) (θ : Circle) :
    S.phase (S.polar (x, r, θ)) = θ := by
  refine Subtype.ext ?_
  show S.fn (S.polar (x, r, θ) : M) / ((‖S.fn (S.polar (x, r, θ) : M)‖ : ℝ) : ℂ) = _
  rw [S.norm_fn_polar, S.fn_polar, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 r.2.1.ne')]

/-- The phase transforms by the character. -/
theorem phase_smul (g : G) (y : S.Punctured) :
    S.phase ⟨g • (y : M), S.smul_ne_zero g y⟩ = χ g * S.phase y := by
  refine Subtype.ext ?_
  show S.fn (g • (y : M)) / ((‖S.fn (g • (y : M))‖ : ℝ) : ℂ) =
    (χ g : ℂ) * (S.fn (y : M) / ((‖S.fn (y : M)‖ : ℝ) : ℂ))
  rw [S.norm_fn_smul, S.fn_smul, mul_div_assoc]

variable [ContinuousConstSMul G M]

/-- The action on the points with nonzero value. -/
def smulPunctured (g : G) : C(S.Punctured, S.Punctured) :=
  ⟨fun y => ⟨g • (y : M), S.smul_ne_zero g y⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- The action keeps the orientation of the points with nonzero value. -/
theorem mapsOrientation_smulPunctured {O : singularChain M 4 → M → Prop} (hO : IsOrientation O)
    (g : G) (hg : MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O) :
    MapsOrientation (S.smulPunctured g) (pullbackOrientation S.incl O)
      (pullbackOrientation S.incl O) := by
  intro z y hz
  refine pullbackOrientation_of_push Subtype.val_injective ?_
  have h := hg _ _ (mapsOrientation_pullbackOrientation_self hO (ι := S.incl)
    Subtype.val_injective z y hz)
  rw [← singularChainPush_comp] at h ⊢
  exact h

/-- **The cap of a section without zeros.** -/
theorem exists_cap_of_isEmpty [IsEmpty F] [T2Space M] [CompactSpace M]
    {O : singularChain M 4 → M → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O) :
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : MulAction G H)
      (_ : ContinuousConstSMul G H) (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M')
      (_ : CompactSpace M') (_ : MulAction G M') (_ : ContinuousConstSMul G M'),
      Nonempty (S.Cap O H M') := by
  let H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⊥
  have : IsEmpty H := ⟨fun x => x.2⟩
  let _ : MulAction G H :=
    { smul := fun _ h => h
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul G H := ⟨fun _ => continuous_id⟩
  have hne : ∀ x : M, S.fn x ≠ 0 := fun x h => by
    obtain ⟨a, -⟩ := S.exists_tube (x := x) (by rw [h, norm_zero]; exact one_pos)
    exact isEmptyElim a
  let back : C(M, S.Punctured) := ⟨fun x => ⟨x, hne x⟩, continuous_id.subtype_mk _⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, M,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    collar := ⟨fun p => isEmptyElim p.1, by fun_prop⟩
    isOpenEmbedding_collar := IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
      (fun p => isEmptyElim p.1) fun U _ => by
        rw [Set.eq_empty_of_isEmpty (_ '' U)]
        exact isOpen_empty
    isClosed_collar := fun r => isClosed_discrete _
    orientation := O
    isOrientation := hO
    mapsOrientation_smul := hg
    angle := S.phase.comp back
    angle_smul := fun g x => S.phase_smul g (back x)
    body := S.incl
    isOpenEmbedding_body :=
      (isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal
    body_smul := fun g y => rfl
    mapsOrientation_body := mapsOrientation_pullbackOrientation_self hO Subtype.val_injective
    angle_body := fun y => rfl
    cap := ⟨fun p => isEmptyElim p.1, by fun_prop⟩
    isOpenEmbedding_cap := IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
      (fun p => isEmptyElim p.1) fun U _ => by
        rw [Set.eq_empty_of_isEmpty U, image_empty]
        exact isOpen_empty
    cap_smul := fun g h => isEmptyElim h
    angle_cap := fun p => isEmptyElim p.1
    range_union := eq_univ_of_forall fun x => Or.inl ⟨back x, rfl⟩
    cap_collar := fun x => isEmptyElim x
    exists_collar_of_eq := fun y h => isEmptyElim h }⟩⟩

variable [T2Space M] [CompactSpace M] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite G]
  [ContinuousConstSMul G F]

/-- **Every tubed section has a cap.**  The group is embedded in the circle by the character and
acts smoothly and freely on the zero surface. -/
theorem exists_cap (hχ : Injective χ) {O : singularChain M 4 → M → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hsm : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : F → F))
    (hfree : ∀ (g : G) (a : F), g • a = a → g = 1) :
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : MulAction G H)
      (_ : ContinuousConstSMul G H) (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M')
      (_ : CompactSpace M') (_ : MulAction G M') (_ : ContinuousConstSMul G M'),
      Nonempty (S.Cap O H M') := by
  classical
  rcases isEmpty_or_nonempty F with hF | hF
  · exact S.exists_cap_of_isEmpty hO hg
  obtain ⟨oF, hoF, hOF⟩ := S.exists_orientation_surface hO hg hsm
  obtain ⟨H, _, _, _, _, _, _, oH, col, hgsm, hgoH, hcol, hcold, hcolo, hcolg, hcore, hend⟩ :=
    Knot.CassonGordon.exists_equivariant_filling χ hχ hsm hfree oF hoF
  -- the two sides of the overlap
  let B := H × Circle
  let a := S.tubeCoords
  have ha : IsOpenEmbedding a := S.isOpenEmbedding_tubeCoords
  let b : C((Circle × ℝ) × F, B) := ⟨fun q => (col (q.1.2, q.2), q.1.1),
    (hcol.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_fst.comp continuous_fst)⟩
  let ord : (Circle × ℝ) × F ≃ₜ (ℝ × F) × Circle :=
    (Homeomorph.prodAssoc _ _ _).trans (Homeomorph.prodComm _ _)
  have hb : IsOpenEmbedding b := (hcol.prodMap IsOpenEmbedding.id).comp ord.isOpenEmbedding
  obtain ⟨D, hU, hV, hσ, hτ⟩ := exists_openGluing_of_isOpenEmbedding ha hb
  have hUm : ∀ q, a q ∈ D.U := fun q => show a q ∈ (D.U : Set S.Punctured) from hU.ge ⟨q, rfl⟩
  have hmemU : ∀ {y : S.Punctured}, y ∈ D.U → ∃ q, a q = y := fun {y} hy => hU.le hy
  have hglue : ∀ q, D.inl (a q) = D.inr (b q) := fun q => by
    rw [← hσ q]
    exact (D.inr_σ (hUm q)).symm
  let inlC : C(S.Punctured, D.Space) := ⟨D.inl, D.continuous_inl⟩
  let inrC : C(B, D.Space) := ⟨D.inr, D.continuous_inr⟩
  have hnorm : ∀ θ t x, ‖S.fn (a ((θ, t), x) : M)‖ = (radiusHomeomorph t : ℝ) := fun θ t x => by
    rw [show a ((θ, t), x) = S.polar (x, radiusHomeomorph t, θ) from rfl, S.norm_fn_polar]
  have hcollar : ∀ y : S.Punctured, ‖S.fn (y : M)‖ < 1 → y ∈ D.U := fun y hy => by
    obtain ⟨x, r, θ, rfl, -⟩ := S.exists_polar y hy
    obtain ⟨t, rfl⟩ := radiusHomeomorph.surjective r
    exact hUm ((θ, t), x)
  set r₀ : ℝ := (radiusHomeomorph 0 : ℝ) with hr₀
  have hr₀0 : 0 < r₀ := (radiusHomeomorph 0).2.1
  have hr₀1 : r₀ < 1 := (radiusHomeomorph 0).2.2
  have hrad : ∀ t, r₀ ≤ (radiusHomeomorph t : ℝ) ↔ 0 ≤ t := fun t => radiusHomeomorph_le_iff 0 t
  -- the glued space is closed
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun y p hy hp => ?_
    refine ⟨{w | r₀ < ‖S.fn (w : M)‖}, (col '' (Ici (0 : ℝ) ×ˢ univ))ᶜ ×ˢ univ,
      isOpen_lt continuous_const (S.fn.continuous.comp continuous_subtype_val).norm,
      (hend 0).isOpen_compl.prod isOpen_univ,
      hr₀1.trans_le (not_lt.1 fun h => hy (hcollar y h)), ⟨?_, mem_univ _⟩, ?_⟩
    · rintro ⟨⟨t, x⟩, -, hh⟩
      exact hp (show p ∈ (D.V : Set B) from hV.ge ⟨((p.2, t), x), Prod.ext hh rfl⟩)
    · rintro w hw hwU ⟨hw', -⟩
      obtain ⟨⟨⟨θ, t⟩, x⟩, rfl⟩ := hmemU hwU
      rw [hσ] at hw'
      have hw0 : r₀ < ‖S.fn (a ((θ, t), x) : M)‖ := hw
      rw [hnorm] at hw0
      exact hw' ⟨(t, x), ⟨(hrad t).1 hw0.le, mem_univ _⟩, rfl⟩
  have hcpt : CompactSpace D.Space := by
    have hK : IsCompact {y : S.Punctured | r₀ ≤ ‖S.fn (y : M)‖} := by
      refine IsInducing.subtypeVal.isCompact_preimage' (K := {x : M | r₀ ≤ ‖S.fn x‖})
        (isClosed_le continuous_const S.fn.continuous.norm).isCompact ?_
      rw [Subtype.range_coe_subtype]
      exact fun x hx => norm_pos_iff.1 (hr₀0.trans_le hx)
    refine D.compactSpace hK ((hcore 0).prod (isCompact_univ (X := Circle))) (fun y => ?_)
      fun p => ?_
    · by_cases hy : r₀ ≤ ‖S.fn (y : M)‖
      · exact Or.inl hy
      refine Or.inr ⟨hcollar y (by linarith), ?_⟩
      obtain ⟨⟨⟨θ, t⟩, x⟩, rfl⟩ := hmemU (hcollar y (by linarith))
      rw [hσ]
      refine ⟨?_, mem_univ _⟩
      rintro ⟨⟨t', x'⟩, ⟨ht', -⟩, h⟩
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (hcol.injective h)
      rw [hnorm, hrad] at hy
      exact hy (le_of_lt ht')
    · by_cases hp : p.1 ∈ col '' (Ioi (0 : ℝ) ×ˢ univ)
      · obtain ⟨⟨t, x⟩, ⟨ht, -⟩, hh⟩ := hp
        have hpb : p = b ((p.2, t), x) := Prod.ext hh.symm rfl
        refine Or.inr ⟨hpb ▸ (show b ((p.2, t), x) ∈ (D.V : Set B) from hV.ge ⟨_, rfl⟩), ?_⟩
        rw [hpb, hτ]
        show r₀ ≤ ‖S.fn (a ((p.2, t), x) : M)‖
        rw [hnorm, hrad]
        exact le_of_lt ht
      · exact Or.inl ⟨hp, mem_univ _⟩
  -- the action
  let gB : G → C(B, B) := fun g => ⟨fun p => (g • p.1, χ g * p.2),
    ((continuous_const_smul g).comp continuous_fst).prodMk
      (continuous_const.mul continuous_snd)⟩
  have hga : ∀ g θ t x, S.smulPunctured g (a ((θ, t), x)) = a ((χ g * θ, t), g • x) :=
    fun g θ t x => Subtype.ext (S.smul_tubeCoords g θ t x)
  have hgb : ∀ g θ t x, gB g (b ((θ, t), x)) = b ((χ g * θ, t), g • x) :=
    fun g θ t x => Prod.ext (hcolg g t x) rfl
  have hcompat : ∀ g, ∀ y ∈ D.U, D.inl (S.smulPunctured g y) = D.inr (gB g (D.σ y)) := by
    intro g y hy
    obtain ⟨⟨⟨θ, t⟩, x⟩, rfl⟩ := hmemU hy
    rw [hσ, hga, hgb]
    exact hglue _
  let act : G → D.Space → D.Space := fun g =>
    D.desc (D.inl ∘ S.smulPunctured g) (D.inr ∘ gB g)
  have hactl : ∀ g y, act g (D.inl y) = D.inl (S.smulPunctured g y) := fun g y => rfl
  have hactr : ∀ g p, act g (D.inr p) = D.inr (gB g p) := fun g p => D.desc_inr (hcompat g) p
  have hdescc : ∀ {Z : Type} [TopologicalSpace Z] {f : S.Punctured → Z} {f' : B → Z},
      Continuous f → Continuous f' → (∀ y ∈ D.U, f y = f' (D.σ y)) →
        Continuous (D.desc f f') := by
    intro Z _ f f' hf hf' hff'
    refine continuous_coinduced_dom.2 ?_
    have he : D.desc f f' ∘ D.proj = Sum.elim f f' := funext fun s => by
      rcases s with y | p
      · rfl
      · exact D.desc_inr hff' p
    rw [he]
    exact hf.sumElim hf'
  let _ : MulAction G D.Space :=
    { smul := act
      one_smul := fun w => by
        show act 1 w = w
        obtain ⟨y | p, rfl⟩ := D.surjective_proj w
        · exact congrArg D.inl (Subtype.ext (one_smul G (y : M)))
        · show act 1 (D.inr p) = D.inr p
          rw [hactr]
          exact congrArg D.inr (Prod.ext (one_smul G p.1) (by
            show χ 1 * p.2 = p.2
            rw [map_one, one_mul]))
      mul_smul := fun g h w => by
        show act (g * h) w = act g (act h w)
        obtain ⟨y | p, rfl⟩ := D.surjective_proj w
        · exact congrArg D.inl (Subtype.ext (mul_smul g h (y : M)))
        · show act (g * h) (D.inr p) = act g (act h (D.inr p))
          rw [hactr, hactr, hactr]
          exact congrArg D.inr (Prod.ext (mul_smul g h p.1) (by
            show χ (g * h) * p.2 = χ g * (χ h * p.2)
            rw [map_mul, mul_assoc])) }
  have hcsmul : ContinuousConstSMul G D.Space := ⟨fun g =>
    hdescc (D.continuous_inl.comp (S.smulPunctured g).continuous)
      (D.continuous_inr.comp (gB g).continuous) (hcompat g)⟩
  -- the orientations of the two sides
  let p₀ : C((Circle × ℝ) × F, M) := S.incl.comp a
  have hincl : IsOpenEmbedding S.incl :=
    (isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal
  have hp₀ : IsOpenEmbedding p₀ := hincl.comp ha
  let OA := pullbackOrientation S.incl O
  have hOA : IsOrientation OA := hO.pullback hincl.isLocalHomeomorph
  let oY := Surface.circleOrientation.prod oH
  let OY : singularChain (Circle × H) 4 → Circle × H → Prop :=
    fun z y => Manifold.IsLocalCycleAt oY z y
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hOY : IsOrientation OY := Manifold.isOrientation_isLocalCycleAt oY hfin (by norm_num)
    fun y => BoundarylessManifold.isInteriorPoint
  let sw : C(B, Circle × H) := ⟨Prod.swap, continuous_swap⟩
  have hsw : IsOpenEmbedding sw := (Homeomorph.prodComm H Circle).isOpenEmbedding
  let OB := pullbackOrientation sw OY
  have hOB : IsOrientation OB := hOY.pullback hsw.isLocalHomeomorph
  let oX := (Surface.circleOrientation.prod Manifold.lineOrientation).prod oF
  let OX : singularChain ((Circle × ℝ) × F) 4 → (Circle × ℝ) × F → Prop :=
    fun z q => Manifold.IsLocalCycleAt oX z q
  have hfinX : Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 2)) = 4 := by simp
  have hOX : IsOrientation OX := Manifold.isOrientation_isLocalCycleAt oX hfinX (by norm_num)
    fun y => BoundarylessManifold.isInteriorPoint
  have haO : MapsOrientation a OX OA := fun z q hz => by
    refine pullbackOrientation_of_push hincl.injective ?_
    rw [← singularChainPush_comp]
    exact mapsOrientation_pullbackOrientation_self hO hp₀.injective z q ((hOF z q).2 hz)
  let b' : C((Circle × ℝ) × F, Circle × H) := sw.comp b
  let assoc : ((Circle × ℝ) × F) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2),
      (𝓡 1).prod ((𝓘(ℝ, ℝ)).prod (𝓡 2))⟯ Circle × ℝ × F :=
    { toEquiv := Equiv.prodAssoc Circle ℝ F
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  have hb'd : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) ((𝓡 1).prod (𝓡 3)) ∞ b' :=
    fun q => IsLocalDiffeomorphAt.comp ((𝓡 1).prod (𝓡 3)) _
      (assoc.isLocalDiffeomorph q)
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap hcold) _)
  have hb'o : ∀ q, oX.PreservesAt oY b' q := fun q => by
    refine Manifold.Orientation.PreservesAt.comp (f := Equiv.prodAssoc Circle ℝ F) (x := q)
      (Manifold.Orientation.PreservesAt.prodMap (f := id) (g := col) (p := (q.1.1, q.1.2, q.2))
        (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hcolo _) mdifferentiableAt_id
        ((hcold _).mdifferentiableAt (by simp)))
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.preserves_prodAssoc _ _ _) q)
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap hcold) _ |>.mdifferentiableAt
        (by simp))
      ((assoc.isLocalDiffeomorph q).mdifferentiableAt (by simp))
  have hbO : MapsOrientation b OX OB := fun z q hz => by
    refine pullbackOrientation_of_push hsw.injective ?_
    rw [← singularChainPush_comp]
    exact Manifold.IsLocalCycleAt.push hfinX b' BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint ((hb'd q).mdifferentiableAt (by simp)) (hb'o q)
      (fun q' h => (hsw.injective.comp hb.injective) h) hz
  have hgBO : ∀ g, MapsOrientation (gB g) OB OB := fun g z p hz => by
    refine pullbackOrientation_of_push hsw.injective ?_
    let gY : C(Circle × H, Circle × H) := ⟨Prod.map (χ g * ·) (g • ·),
      (continuous_const_mul _).prodMap (continuous_const_smul g)⟩
    have h := Manifold.IsLocalCycleAt.push hfin gY BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint
      (((contMDiff_mul_left (n := ∞)).prodMap (hgsm g)).mdifferentiableAt (by simp))
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1
          (Surface.preserves_circleOrientation_mul_left (χ g)) _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hgoH g) _)
        ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
        ((hgsm g).mdifferentiableAt (by simp)))
      (fun y hy => ((mul_right_injective (χ g)).prodMap (MulAction.injective g)) hy)
      (mapsOrientation_pullbackOrientation_self hOY hsw.injective z p hz)
    rw [← singularChainPush_comp] at h ⊢
    exact h
  -- the glued orientation
  let N : Bool → Type := fun i => match i with
    | true => S.Punctured
    | false => B
  let topN : ∀ i, TopologicalSpace (N i) := fun i => match i with
    | true => inferInstanceAs (TopologicalSpace S.Punctured)
    | false => inferInstanceAs (TopologicalSpace B)
  let f : ∀ i, C(N i, D.Space) := fun i => match i with
    | true => inlC
    | false => inrC
  let ON : ∀ i, singularChain (N i) 4 → N i → Prop := fun i => match i with
    | true => OA
    | false => OB
  have hmixed : ∀ q zA zB, OA zA (a q) → OB zB (b q) →
      HomologousRel {D.inl (a q)}ᶜ (singularChainPush 4 inlC zA) (singularChainPush 4 inrC zB) := by
    intro q zA zB hzA hzB
    obtain ⟨_, hN, z₀, -, hz₀⟩ := hOX.exists_nhds q
    have hz₀q := hz₀ q (mem_of_mem_nhds hN)
    have h1 := (hOA.homologousRel hzA (haO z₀ q hz₀q)).singularChainPush_compl (f := inlC)
      D.inl_injective
    have h2 := (hOB.homologousRel (hbO z₀ q hz₀q) hzB).singularChainPush_compl (f := inrC)
      D.inr_injective
    rw [image_singleton, ← singularChainPush_comp] at h1 h2
    rw [show inrC (b q) = D.inl (a q) from (hglue q).symm] at h2
    rw [show inlC.comp a = inrC.comp b from ContinuousMap.ext hglue] at h1
    exact h1.trans h2
  have hinlO : MapsOrientation inlC OA (gluedOrientation f ON) :=
    mapsOrientation_gluedOrientation (f := f) (O := ON) true
  have hinrO : MapsOrientation inrC OB (gluedOrientation f ON) :=
    mapsOrientation_gluedOrientation (f := f) (O := ON) false
  have hagree : OrientationsAgree f ON := by
    rintro (_ | _) (_ | _) x y z z' hxy hz hz'
    · obtain rfl : x = y := D.inr_injective hxy
      have h := (hOB.homologousRel hz hz').singularChainPush_compl (f := inrC) D.inr_injective
      rwa [image_singleton] at h
    · obtain ⟨hy, hyx⟩ := D.inl_eq_inr_iff.1 hxy.symm
      obtain ⟨q, rfl⟩ := hmemU hy
      rw [hσ] at hyx
      subst hyx
      have h := (hmixed q z' z hz' hz).symm
      rwa [show D.inl (a q) = inrC (b q) from hglue q] at h
    · obtain ⟨hy, hyx⟩ := D.inl_eq_inr_iff.1 hxy
      obtain ⟨q, rfl⟩ := hmemU hy
      rw [hσ] at hyx
      subst hyx
      exact hmixed q z z' hz hz'
    · obtain rfl : x = y := D.inl_injective hxy
      have h := (hOA.homologousRel hz hz').singularChainPush_compl (f := inlC) D.inl_injective
      rwa [image_singleton] at h
  have hOD : IsOrientation (gluedOrientation f ON) := by
    refine isOrientation_gluedOrientation ?_ ?_ ?_ hagree
    · rintro (_ | _)
      · exact D.isOpenEmbedding_inr
      · exact D.isOpenEmbedding_inl
    · intro w
      obtain ⟨y | p, rfl⟩ := D.surjective_proj w
      · exact ⟨true, y, rfl⟩
      · exact ⟨false, p, rfl⟩
    · rintro (_ | _)
      · exact hOB
      · exact hOA
  have hmaps : ∀ g : G, MapsOrientation ((Homeomorph.smul g : D.Space ≃ₜ D.Space) :
      C(D.Space, D.Space)) (gluedOrientation f ON) (gluedOrientation f ON) := by
    intro g
    refine mapsOrientation_gluedOrientation_of_forall (MulAction.injective g) hOD ?_
    rintro (_ | _)
    · have h : ((Homeomorph.smul g : D.Space ≃ₜ D.Space) : C(D.Space, D.Space)).comp inrC =
          inrC.comp (gB g) := ContinuousMap.ext (hactr g)
      show MapsOrientation (((Homeomorph.smul g : D.Space ≃ₜ D.Space) :
        C(D.Space, D.Space)).comp inrC) OB _
      rw [h]
      exact mapsOrientation_comp_of_mapsOrientation (hgBO g) hinrO
    · have h : ((Homeomorph.smul g : D.Space ≃ₜ D.Space) : C(D.Space, D.Space)).comp inlC =
          inlC.comp (S.smulPunctured g) := ContinuousMap.ext (hactl g)
      show MapsOrientation (((Homeomorph.smul g : D.Space ≃ₜ D.Space) :
        C(D.Space, D.Space)).comp inlC) OA _
      rw [h]
      exact mapsOrientation_comp_of_mapsOrientation (S.mapsOrientation_smulPunctured hO g (hg g))
        hinlO
  -- the angle and the collar
  have hang : ∀ y ∈ D.U, S.phase y = (D.σ y).2 := fun y hy => by
    obtain ⟨⟨⟨θ, t⟩, x⟩, rfl⟩ := hmemU hy
    rw [hσ]
    exact S.phase_polar _ _ _
  let angle : C(D.Space, Circle) :=
    ⟨D.desc S.phase Prod.snd, hdescc S.phase.continuous continuous_snd hang⟩
  have hangr : ∀ p, angle (D.inr p) = p.2 := fun p => D.desc_inr hang p
  let ord' : F × Ioo (0 : ℝ) 1 ≃ₜ ℝ × F :=
    ((Homeomorph.refl F).prodCongr radiusHomeomorph.symm).trans (Homeomorph.prodComm F ℝ)
  have hcl : ∀ x r θ, b ((θ, radiusHomeomorph.symm r), x) = (col (ord' (x, r)), θ) :=
    fun x r θ => rfl
  have hal : ∀ x r θ, a ((θ, radiusHomeomorph.symm r), x) = S.polar (x, r, θ) := fun x r θ => by
    show S.polar (x, radiusHomeomorph (radiusHomeomorph.symm r), θ) = _
    rw [radiusHomeomorph.apply_symm_apply]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D.Space,
    inferInstance, hT2, hcpt, inferInstance, hcsmul, ⟨{
    collar := ⟨col ∘ ord', hcol.continuous.comp ord'.continuous⟩
    isOpenEmbedding_collar := hcol.comp ord'.isOpenEmbedding
    isClosed_collar := fun r => ?_
    orientation := gluedOrientation f ON
    isOrientation := hOD
    mapsOrientation_smul := hmaps
    angle := angle
    angle_smul := fun g w => ?_
    body := inlC
    isOpenEmbedding_body := D.isOpenEmbedding_inl
    body_smul := fun g y => rfl
    mapsOrientation_body := hinlO
    angle_body := fun y => rfl
    cap := inrC
    isOpenEmbedding_cap := D.isOpenEmbedding_inr
    cap_smul := fun g h θ => hactr g (h, θ)
    angle_cap := hangr
    range_union := ?_
    cap_collar := fun x r θ => ?_
    exists_collar_of_eq := fun y h θ hyh => ?_ }⟩⟩
  · convert hend (radiusHomeomorph.symm r) using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, r'⟩, ⟨-, hr'⟩, rfl⟩
      refine ⟨(radiusHomeomorph.symm r', x), ⟨(radiusHomeomorph_le_iff _ _).1 ?_, mem_univ _⟩, rfl⟩
      rw [radiusHomeomorph.apply_symm_apply, radiusHomeomorph.apply_symm_apply]
      exact hr'
    · rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      refine ⟨(x, radiusHomeomorph t), ⟨mem_univ _, ?_⟩, ?_⟩
      · show r ≤ radiusHomeomorph t
        rw [← radiusHomeomorph.apply_symm_apply r]
        exact (radiusHomeomorph_le_iff _ _).2 ht
      · show col (radiusHomeomorph.symm (radiusHomeomorph t), x) = col (t, x)
        rw [radiusHomeomorph.symm_apply_apply]
  · obtain ⟨y | p, rfl⟩ := D.surjective_proj w
    · exact S.phase_smul g y
    · show angle (act g (D.inr p)) = χ g * angle (D.inr p)
      rw [hactr, hangr, hangr]
      rfl
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨y | p, rfl⟩ := D.surjective_proj w
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  · show D.inr (col (ord' (x, r)), θ) = D.inl (S.polar (x, r, θ))
    rw [← hcl x r θ, ← hal x r θ]
    exact (hglue _).symm
  · obtain ⟨hy, hσy⟩ := D.inl_eq_inr_iff.1 hyh
    obtain ⟨⟨⟨φ, t⟩, x⟩, rfl⟩ := hmemU hy
    rw [hσ] at hσy
    refine ⟨x, radiusHomeomorph t, (congrArg Prod.fst hσy).symm.trans ?_⟩
    show col (t, x) = col (radiusHomeomorph.symm (radiusHomeomorph t), x)
    rw [radiusHomeomorph.symm_apply_apply]

end TubedSection

end FurtherProofs.RationalSurgery.AlgebraicTopology
