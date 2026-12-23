/-
Gluing on the total spaces of the Hodge bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerProduct
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.Hodge.ClassLaws
import Canon.Lemmas.GromovWitten.Hodge.GlueLimit
import Canon.Lemmas.GromovWitten.Hodge.TotalLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps

/-!
# Gluing on the total spaces of the Hodge bundles

Converging regular differentials on the curves of a gluing glue to converging differentials on the
glued curves.  So gluing of differentials is a continuous map of the total spaces of the Hodge
bundles.

## Main definitions

* `GromovWitten.glueTotal`: gluing of differentials along a pattern.
* `GromovWitten.glueSepTotal`: gluing of two differentials at the last marked points.

## Main results

* `GromovWitten.tendsToForm_glueForms`: gluings of converging differentials converge.
* `GromovWitten.evenPullback_glueSepMap_hodgeClass`: the Chern classes at a separating node.
-/

open Filter Function Metric Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open CurveBundle

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n} {ι : Type}
  {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
  {Ds : ∀ v, ℕ → StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
  {k : ∀ a v, (Ds v a).carrier → (D a).carrier} {h : ∀ v a, (Cs v).carrier → (Ds v a).carrier}
  {H : ∀ a, C.carrier → (D a).carrier}

/-- **Gluings of converging differentials converge.** -/
theorem tendsToForm_glueForms (hi : IsGluingBy C Cs joins leg i)
    (hk : ∀ a, IsGluingBy (D a) (fun v => Ds v a) joins leg (k a))
    (hH : ∀ a v x, H a (i v x) = k a v (h v a x)) (hC : IsNearLimit C D H)
    (hCs : ∀ v, IsNearLimit (Cs v) (Ds v) (h v)) {η : ∀ v a, regularOneForms (Ds v a).node}
    {η₀ : ∀ v, regularOneForms (Cs v).node}
    (hη : ∀ v, TendsToForm atTop (h v) (range (specialPoint (Cs v)))
      (fun a => (η v a : atlas ℂ (Ds v a).carrier → ℂ → ℂ)) (η₀ v)) :
    TendsToForm atTop H (range (specialPoint C)) (fun a => (glueForms (hk a).toIsGluingMap
      fun v => η v a : atlas ℂ (D a).carrier → ℂ → ℂ)) (glueForms hi.toIsGluingMap η₀) := by
  have := C.compactSpace
  have := fun v => nonempty_carrier (Cs v)
  have := fun v a => nonempty_carrier (Ds v a)
  have hfin := finite_range (specialPoint C)
  obtain ⟨p, hp, hpU, hreg⟩ := exists_regularValues_bijective (node := C.node)
    hfin.isClosed.isOpen_compl fun w => by
      obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem hfin w
      exact ⟨v, hvU, hv⟩
  have hx : ∀ j, ∃ v x, i v x = p j ∧ x ∉ range (specialPoint (Cs v)) := fun j => by
    obtain ⟨⟨v, x⟩, hx⟩ := hi.bijective.2 (p j)
    refine ⟨v, x, hx, fun hs => (hpU j).1 ?_⟩
    rw [range_specialPoint] at hs ⊢
    exact hi.special_eq ▸ mem_iUnion.2 ⟨v, x, hs, hx⟩
  choose v x hxp hxs using hx
  choose z r φ hz hφ using fun j => (hCs (v j)).isCurveLimit.exists_coordinates (x j) (hxs j)
  have he := fun j => hi.isOpenEmbedding (v j)
  have hd := fun j a => (hk a).isOpenEmbedding (v j)
  have hzp : ∀ j, imageCoordinate (he j) (z j) (p j) = z j (x j) := fun j => by
    rw [← hxp, imageCoordinate_apply]
  have hps : ∀ j, p j ∈ (imageCoordinate (he j) (z j)).source := fun j => by
    rw [← hxp, apply_mem_source_imageCoordinate]
    exact hz j
  obtain ⟨P, hPz, hPφ⟩ := hC.isCurveLimit.exists_poleCoordinates hp (fun j => (hpU j).1) hps
    (φ := fun j a => imageCoordinate (hd j a) (φ j a)) (r := r) fun j => by
      rw [hzp]
      exact (hφ j).image (hi.mdifferentiable _) (he j) (fun a => (hk a).mdifferentiable _) (hd j)
        fun a y => hH a (v j) y
  refine tendsToForm_of_tendsto P hC.isCurveLimit isPoleFamily_comp hp hreg.1 fun j => ?_
  rw [hPz, hPφ]
  have h1 := hη (v j) (x j) (hxs j) (z j) (r j) (φ j) (hz j) (hφ j) (fun a => h (v j) a (x j))
    fun V hV => Eventually.of_forall fun a => ⟨x j, mem_of_mem_nhds hV, rfl⟩
  rw [(isPullbackAt_glueForms hi.toIsGluingMap η₀ (hxp j ▸ (hpU j).2)).coefficient_eq
    (hi.mdifferentiable _) (hφ j).mem_atlas (imageCoordinate_mem (he j) _ (hi.mdifferentiable _)
      (hφ j).mem_atlas) (hz j) (hxp j ▸ hps j) (.of_forall fun y => imageCoordinate_apply _ _ y),
    hxp] at h1
  refine h1.congr' ?_
  filter_upwards [(hφ j).eventually_chart, hC.isCurveLimit.eventually_injOn {p j}
    isCompact_singleton (disjoint_singleton_left.2 (hpU j).1)] with a hc hn
  have hs : h (v j) a (x j) ∈ (φ j a).source := by
    simpa only [(z j).left_inv (hz j)] using hc.2.1 (mem_ball_self (hφ j).pos)
  have hHp : k a (v j) (h (v j) a (x j)) = H a (p j) := by rw [← hxp, hH]
  rw [(isPullbackAt_glueForms (hk a).toIsGluingMap (fun v => η v a) (fun hb => ?_)).coefficient_eq
    ((hk a).mdifferentiable _) hc.1 (imageCoordinate_mem (hd j a) _ ((hk a).mdifferentiable _) hc.1)
      hs ((apply_mem_source_imageCoordinate (hd j a) _).2 hs)
      (.of_forall fun y => imageCoordinate_apply _ _ y), hHp]
  · rfl
  · obtain ⟨l, hl⟩ | ⟨l, hl⟩ := hb
    exacts [(hn.2 l).1 ⟨p j, rfl, hHp.symm.trans hl.symm⟩,
      (hn.2 l).2 ⟨p j, rfl, hHp.symm.trans hl.symm⟩]

/-- A gluing comes with maps that show it. -/
theorem _root_.StableNodalCurve.IsGluing.exists_isGluingBy (h : C.IsGluing Cs joins leg) :
    ∃ i, IsGluingBy C Cs joins leg i := by
  obtain ⟨h0, i, h1, h2, h3, h4⟩ := h
  exact ⟨i, ⟨⟨fun v => (h1 v).1, fun v => (h1 v).2, h2, h3⟩, h0, h4⟩⟩

/-- Isomorphic differentials glue to isomorphic differentials. -/
theorem total_mk_glueForms_eq {E : StableNodalCurve g n} {Es : ∀ v, StableNodalCurve (gs v) (ns v)}
    {j : ∀ v, (Es v).carrier → E.carrier} (hi : IsGluingBy C Cs joins leg i)
    (hj : IsGluingBy E Es joins leg j) {η : ∀ v, regularOneForms (Cs v).node}
    {η' : ∀ v, regularOneForms (Es v).node}
    (h : ∀ v, Total.mk (V := hodgeBundle (gs v) (ns v)) (η v) =
      Total.mk (V := hodgeBundle (gs v) (ns v)) (η' v)) :
    Total.mk (V := hodgeBundle g n) (glueForms hi.toIsGluingMap η) =
      Total.mk (V := hodgeBundle g n) (glueForms hj.toIsGluingMap η') := by
  choose φ hφ hη using fun v => Total.mk_eq_mk_iff.1 (h v)
  obtain ⟨H, hH, hHi⟩ := exists_isNodalIso_of_gluingMaps
    (fun v => ⟨hi.mdifferentiable v, hi.isOpenEmbedding v⟩) hi.bijective hi.nodePairs_eq hi.mark_eq
    (fun v => ⟨hj.mdifferentiable v, hj.isOpenEmbedding v⟩) hj.bijective hj.nodePairs_eq hj.mark_eq
    (Equiv.refl _) φ id (fun v => (hφ v).1)
    (fun p => Sigma.ext rfl (heq_of_eq ((hφ p.1).2 p.2))) (by rw [Sym2.map_id, image_id])
    fun _ => rfl
  refine Total.mk_eq_mk_iff.2 ⟨H, hH, ?_⟩
  exact (regularMap_glueForms _ _ φ hφ hH hHi η).trans (congrArg _ (funext hη))

variable [Fintype ι] (hP : IsGluingPattern gs ns g n joins leg)

include hP in
/-- Every family of stable curves has a gluing, with maps that show it. -/
theorem exists_isGluingBy (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) :
    ∃ (C : StableNodalCurve g n) (i : ∀ v, (Cs v).carrier → C.carrier),
      IsGluingBy C Cs joins leg i :=
  (exists_isGluing hP Cs).imp fun _ h => h.exists_isGluingBy

include hP in
/-- **Gluing of differentials is continuous** on the total spaces of the Hodge bundles. -/
theorem exists_glueTotal :
    ∃ f : C(∀ v, (hodgeBundle (gs v) (ns v)).Total, (hodgeBundle g n).Total),
      ∀ {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {C : StableNodalCurve g n}
        {i : ∀ v, (Cs v).carrier → C.carrier} (hi : IsGluingBy C Cs joins leg i)
        (η : ∀ v, regularOneForms (Cs v).node), f (fun v => Total.mk (η v)) =
          Total.mk (V := hodgeBundle g n) (glueForms hi.toIsGluingMap η) := by
  choose C₀ θ hθ using fun v => Total.exists_mk (V := hodgeBundle (gs v) (ns v))
  choose G j hj using exists_isGluingBy hP
  let f : (∀ v, (hodgeBundle (gs v) (ns v)).Total) → (hodgeBundle g n).Total := fun x =>
    Total.mk (V := hodgeBundle g n) (glueForms (hj fun v => C₀ v (x v)).toIsGluingMap
      fun v => θ v (x v))
  have hf : ∀ {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {C : StableNodalCurve g n}
      {i : ∀ v, (Cs v).carrier → C.carrier} (hi : IsGluingBy C Cs joins leg i)
      (η : ∀ v, regularOneForms (Cs v).node), f (fun v => Total.mk (η v)) =
        Total.mk (V := hodgeBundle g n) (glueForms hi.toIsGluingMap η) := fun hi η =>
    total_mk_glueForms_eq (hj _) hi fun v => hθ v _
  refine ⟨⟨f, continuous_iff_seqContinuous.2 fun x x₀ hx => ?_⟩, hf⟩
  choose Cs Ds h η η₀ hCs hη hev hx₀ using fun v =>
    exists_isNearLimit_of_tendsto (((continuous_apply v).tendsto x₀).comp hx)
  obtain rfl : (fun v => Total.mk (η₀ v)) = x₀ := funext hx₀
  let e := Equiv.ofBijective _ (hj Cs).bijective
  let H : ∀ a, (Σ v, (Cs v).carrier) → (G fun v => Ds v a).carrier := fun a p =>
    j _ p.1 (h p.1 a p.2)
  have hH : ∀ a v y, H a (e.symm (j Cs v y)) = j _ v (h v a y) := fun a v y =>
    congrArg (H a) (e.symm_apply_apply ⟨v, y⟩)
  have hC := IsNearLimit.glue (H := fun a y => H a (e.symm y)) (hj Cs) (fun a => hj _) hH hCs
  have h1 := hC.tendsto_total_mk (tendsToForm_glueForms (hj Cs) (fun a => hj _) hH hC hCs hη)
  rw [← hf (hj Cs) η₀] at h1
  exact h1.congr' ((eventually_all.2 hev).mono fun a ha =>
    (hf (hj _) _).symm.trans (congrArg f (funext ha)))

/-- **Gluing of differentials** on the total spaces of the Hodge bundles. -/
def glueTotal : C(∀ v, (hodgeBundle (gs v) (ns v)).Total, (hodgeBundle g n).Total) :=
  (exists_glueTotal hP).choose

/-- It may be read on any gluing. -/
theorem glueTotal_mk (hi : IsGluingBy C Cs joins leg i) (η : ∀ v, regularOneForms (Cs v).node) :
    glueTotal hP (fun v => Total.mk (V := hodgeBundle (gs v) (ns v)) (η v)) =
      Total.mk (V := hodgeBundle g n) (glueForms hi.toIsGluingMap η) :=
  (exists_glueTotal hP).choose_spec hi η

/-- Each family of differentials has a gluing. -/
theorem exists_glueTotal_eq (x : ∀ v, (hodgeBundle (gs v) (ns v)).Total) :
    ∃ (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (η : ∀ v, regularOneForms (Cs v).node)
      (C : StableNodalCurve g n) (i : ∀ v, (Cs v).carrier → C.carrier)
      (hi : IsGluingBy C Cs joins leg i), (x = fun v => Total.mk (η v)) ∧
        glueTotal hP x = Total.mk (V := hodgeBundle g n) (glueForms hi.toIsGluingMap η) := by
  choose Cs η hx using fun v => (x v).exists_mk
  obtain rfl : (fun v => Total.mk (η v)) = x := funext hx
  obtain ⟨C, i, hi⟩ := exists_isGluingBy hP Cs
  exact ⟨Cs, η, C, i, hi, rfl, glueTotal_mk hP hi η⟩

/-- Gluing of differentials lies over gluing of curves. -/
theorem proj_glueTotal (x : ∀ v, (hodgeBundle (gs v) (ns v)).Total) :
    (glueTotal hP x).proj = glueMap hP fun v => (x v).proj := by
  obtain ⟨Cs, η, C, i, hi, rfl, h⟩ := exists_glueTotal_eq hP x
  rw [h]
  exact (glueMap_eq hP ⟨hi.covers, i, fun v => ⟨hi.mdifferentiable v, hi.isOpenEmbedding v⟩,
    hi.bijective, hi.nodePairs_eq, hi.mark_eq⟩).symm

/-- Gluing of differentials is linear in the scalars. -/
theorem glueTotal_smul (t : ℂ) (x : ∀ v, (hodgeBundle (gs v) (ns v)).Total) :
    glueTotal hP (t • x) = t • glueTotal hP x := by
  obtain ⟨Cs, η, C, i, hi, rfl, h⟩ := exists_glueTotal_eq hP x
  rw [h]
  exact (glueTotal_mk hP hi (t • η)).trans
    (congrArg (Total.mk (V := hodgeBundle g n)) (map_smul (glueForms hi.toIsGluingMap) t η))

/-- Only zero differentials glue to zero. -/
theorem mem_range_zeroSection_of_glueTotal {x : ∀ v, (hodgeBundle (gs v) (ns v)).Total}
    (hx : glueTotal hP x ∈ range (hodgeBundle g n).zeroSection) (v : ι) :
    x v ∈ range (hodgeBundle (gs v) (ns v)).zeroSection := by
  obtain ⟨Cs, η, C, i, hi, rfl, h⟩ := exists_glueTotal_eq hP x
  rw [h] at hx
  exact Total.mk_mem_range_zeroSection.2 (congrFun ((map_eq_zero_iff _
    (glueForms_injective hi.toIsGluingMap)).1 (Total.mk_mem_range_zeroSection.1 hx)) v)

section Separating

variable {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)

/-- **Gluing of two differentials** at the last marked points of their curves, on the total spaces
of the Hodge bundles. -/
def glueSepTotal : C((hodgeBundle g₁ (n₁ + 1)).Total × (hodgeBundle g₂ (n₂ + 1)).Total,
    (hodgeBundle g n).Total) :=
  (glueTotal (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) h h')).comp
    ⟨fun p b => Bool.rec (motive := fun b => (hodgeBundle (cond b g₂ g₁) (cond b n₂ n₁ + 1)).Total)
        p.1 p.2 b,
      continuous_pi fun b => by cases b; exacts [continuous_fst, continuous_snd]⟩

variable (x : (hodgeBundle g₁ (n₁ + 1)).Total) (y : (hodgeBundle g₂ (n₂ + 1)).Total)

/-- It lies over separating gluing of curves. -/
theorem proj_glueSepTotal : (glueSepTotal h h' (x, y)).proj = glueSepMap h h' (x.proj, y.proj) := by
  refine (proj_glueTotal _ _).trans (congrArg (glueMap _) (funext fun b => ?_))
  cases b <;> rfl

/-- It is compatible with the scalars. -/
theorem glueSepTotal_smul (t : ℂ) :
    glueSepTotal h h' (t • x, t • y) = t • glueSepTotal h h' (x, y) := by
  refine Eq.trans (congrArg (glueTotal _) (funext fun b => ?_)) (glueTotal_smul _ t _)
  cases b <;> rfl

variable {x y} in
/-- Only zero differentials glue to zero. -/
theorem mem_range_zeroSection_of_glueSepTotal
    (hxy : glueSepTotal h h' (x, y) ∈ range (hodgeBundle g n).zeroSection) :
    x ∈ range (hodgeBundle g₁ (n₁ + 1)).zeroSection ∧
      y ∈ range (hodgeBundle g₂ (n₂ + 1)).zeroSection :=
  ⟨mem_range_zeroSection_of_glueTotal _ hxy false, mem_range_zeroSection_of_glueTotal _ hxy true⟩

/-- **The Chern classes of the Hodge bundle at a separating node.** -/
theorem evenPullback_glueSepMap_hodgeClass (hg₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hg₂ : 2 < 2 * g₂ + (n₂ + 1)) (j : ℕ) :
    evenPullback (glueSepMap h h') (hodgeClass g n j) = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
      evenFst (hodgeClass g₁ (n₁ + 1) a.1) * evenSnd (hodgeClass g₂ (n₂ + 1) a.2) :=
  evenPullback_hodgeClass_prod (hg := by omega) (hg₁ := hg₁) (hg₂ := hg₂) h
    (map_eulerPolynomial_prod (φ := glueSepTotal h h') _ _ _ _ _ _ (proj_glueSepTotal h h')
      (fun t x y => glueSepTotal_smul h h' x y t)
      (fun x y => mem_range_zeroSection_of_glueSepTotal h h') (by simpa using h) (by simp)) j

end Separating

end GromovWitten

end
