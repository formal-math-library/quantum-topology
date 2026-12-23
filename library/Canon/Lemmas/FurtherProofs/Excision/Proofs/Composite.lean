/-
The two cobordisms of an excision in turn count as the identity.
-/
import Canon.Lemmas.FurtherProofs.Excision.CollaredSlices
import Canon.Lemmas.FurtherProofs.Excision.CountedComposites
import Canon.Lemmas.FurtherProofs.Excision.Proofs.CobordismCounts
import Canon.Lemmas.FurtherProofs.Excision.Proofs.JoinedFields
import Canon.Lemmas.FurtherProofs.Excision.Proofs.JoinedFormPaths
import Canon.Lemmas.FurtherProofs.Excision.ReadDifferential
import Canon.Lemmas.FurtherProofs.Excision.StraightForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Inverse
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.JoinForms
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.RingSymmetry

/-!
# The two cobordisms of an excision in turn

The standard cobordisms of an excision along tori and of the reverse excision are the two halves of
a join.  It is the composite of both, and up to other pieces along two copies of a torus it is a
cylinder.  So the two counts in turn are the identity on cycles, up to boundaries.

## Main result

* `FarTopology.Excision.exists_chainMap_chainMap_eq_add`
-/

open scoped Manifold ContDiff Quaternion
open Set Function InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {D : TorusExcision X X'} {a : TwistedFloerData X (dualClasses D.tori)}
  {b : TwistedFloerData X' (dualClasses D.symm.tori)} {S : D.StandardCobordism}
  {S' : D.symm.StandardCobordism}

/-- The quaternion `i` has length one. -/
private theorem norm_of_eq {q : ℍ[ℝ]} (h : q = ⟨0, 1, 0, 0⟩) : ‖q‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  norm_num

/-- The complement of the tori by the collars of a join. -/
private theorem compl_coreTori {Y : Type} {c : Fin 2 → TorusLine → Y}
    {u : Bool → ℝ × Circle × Circle → Y}
    (h : ∀ o x, u o (0, x) = c (if o then 0 else 1) (x, 0)) :
    (coreTori c)ᶜ = {y | ∀ o x, u o (0, x) ≠ y} := by
  ext y
  simp [coreTori, h, Fin.forall_fin_two, Bool.forall_bool, and_comm]

/-- **The two cobordisms of an excision in turn** give each cycle back, up to a boundary. -/
theorem exists_chainMap_chainMap_eq_add (h : D.IsNonIntegralAway) (hab : D.IsTransported a b)
    (E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices))
    (E' : CobordismData b a S'.left S'.right S'.surface S'.curve (dualClasses S'.slices))
    (hJ : S.IsProductField E.complexField a) (hJ' : S'.IsProductField E'.complexField b)
    (hg : E.IsGood 1) (hg' : E'.IsGood 1) {x : a.Chain} (hx : a.differential x = 0) :
    ∃ y, E'.chainMap (E.chainMap x) = x + a.differential y := by
  classical
  rcases isEmpty_or_nonempty a.OrientedPoint with h0 | ⟨⟨p⟩⟩
  · have : Subsingleton a.Chain := (QuotientAddGroup.mk_surjective (s := _)).subsingleton
    exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty X.Y := ⟨D.collar 0 (1, 0)⟩
  have : Nonempty X'.Y := ⟨D.collar' 0 (1, 0)⟩
  have : Nonempty (Bifold b.atlas) := ‹Nonempty X'.Y›
  obtain ⟨ε, hε, hc⟩ := TorusExcision.exists_isPulledBackAt_tube hJ E.convex_left
  obtain ⟨T₂, G, F, T', F', α, β, κ, u, v, Ψ, m, m', g, g', j, j', hG, hGi, hκ, hκ', hκ₀, hκε, hu,
    hv, hEE⟩ := TorusExcision.exists_areJoined E E' p.connection (le_refl (3 / 2)) hε
  have hΨ := hEE.isCrossing
  -- the complexes over the orbifolds
  obtain ⟨Q, ι, _, _, Δ, hΔ⟩ := TwistedFloerData.exists_isReadBy h a E.convex_left α
  obtain ⟨Q', η, _, _, Δ', hΔ'⟩ := TwistedFloerData.exists_isReadBy h.symm b E.convex_right β
  obtain ⟨ρ, hρ⟩ := exists_injective_nat ι
  obtain ⟨ρ', hρ'⟩ := exists_injective_nat η
  obtain ⟨cls, σ, hr⟩ := hΔ ρ hρ
  obtain ⟨cls', σ', hr'⟩ := hΔ' ρ' hρ'
  -- the join and its halves
  obtain ⟨Z, _, _, _, T₀, F₀, i, r, t, hZ, hi, hrF⟩ := hΨ.isPair.exists_isJoin hΨ.agreesAlong
  obtain ⟨n, hns, hnt, hna, hnp, hni⟩ := hZ.exists_neck hΨ hi hrF
  have hns' (q : ℝ × Bifold b.atlas) (hq : |q.1| < 1) : q ∈ n.source :=
    hns.ge ⟨abs_lt.1 hq, mem_univ _⟩
  have hmid (y) : (∀ o x, v o (0, x) ≠ y) ↔ ∀ o x, u o (0, x) ≠ Ψ.symm y :=
    forall₂_congr fun o x => by rw [← hΨ.apply_of_nonpos o 0 x le_rfl, Ne, Ne, Ψ.eq_symm_apply]
  obtain ⟨e, τ, hτ, he, c, R, hcα, hcβ, hL⟩ := hEE.isHalf.exists_early hZ hi hrF hns' hni
  obtain ⟨e', τ', hτ', he', c', R', hcβ', hcα', hR⟩ := hEE.isHalf'.exists_late hZ hi hrF hns'
    fun s y hs hy => by
      have h1 := hni s (Ψ.symm y) hs ((hmid y).1 hy)
      rwa [Ψ.apply_symm_apply] at h1
  -- the numbers of solutions
  obtain ⟨L, a₁, V₁, hLp, hLc⟩ := hL.exists_isOrbitCount hcα hcβ hg hρ hρ' hr hr'
  obtain ⟨L', a₂, V₂, hLp', hLc'⟩ := hR.exists_isOrbitCount hcβ' hcα' hg' hρ' hρ hr' hr
  -- the two-forms
  have hb : (metricFrame b.metric b.bifold.isOriented E.convex_right).IsPositive T' (.refl _) :=
    hEE.isIdentification.isPositive.symm
  have hn : (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder.IsPositive T₀ n :=
    OpenPartialHomeomorph.refl_trans n ▸ hb.cylinder_refl.trans hna.isPositive
  have hi' (q : ℝ × Bifold a.atlas) (hq : 1 < |q.1|) : q ∈ i.source :=
    hZ.source_left.ge fun hs => (hs.1.trans_lt hq).false
  obtain ⟨θ, hθ, hθE, hθE', ⟨ε₁, hε₁, hθn⟩, ρ₁, hθi⟩ := CobordismData.exists_isFieldFrom_join
    hcα hcβ hL hcβ' hcα' hR hi' hns hnt hnp hn
  have hts (o) (p : ℝ × ℝ × Circle × Circle) : p ∈ (tube (u o)).source :=
    ⟨mem_univ _, hΨ.isPair.source_eq o ▸ mem_univ p.2⟩
  have hαu (o p) := hc hκ hκ' hκε (hu o) (hΨ.agreesAlong o).isPositive p (hts o p)
  have hreg := (isPlain_plainBundle G.toMetricBundle).regular_eq
  obtain ⟨θ', hθ', hθi', hθr'⟩ := hZ.exists_isOrientingForm hΨ.isPair hi.isPositive hrF.isPositive
    (fun o => (agreesAlong_tube (hΨ.agreesAlong o)).isPositive) (fun _ => hreg.ge trivial)
    (isOrientingForm_fieldDual E.convex_left a.field a.bifold.isOriented) hαu
  have hu₀ (o x) : u o (0, x) = D.collar (if o then 0 else 1) (x, 0) := by rw [hu, hκ₀]
  obtain ⟨K, H, hK, hH, rfl, rfl⟩ := hEE.exists_isFormPath hu₀ hab hJ hJ' hZ hi hrF hni
    hτ he hL.source_eq hL.target_eq hL.isPositive hτ' he' hR.source_eq hR.target_eq hR.isPositive
    hθ hθE hθE' ⟨ε₁, hε₁, hθn⟩ hθ' hθi'
  -- the slices have collars
  have hO := compl_coreTori (c := D.collar) hu₀
  have hO' := compl_coreTori (c := D.collar') (u := fun o => v o) fun o x => by rw [hv, hκ₀]
  have hcol := Δ.isCollared hEE.map_mul hEE.isCovered hΨ.isPair hΨ.agreesAlong hO hαu
  have hdiv := Δ'.isDivision hEE.map_mul' hb hEE.isCovered'
  -- two-forms on the halves
  have hfi (k) {c : ℝ} {p : ℝ × (Δ.slice k).Space} (hp : max ρ₁ 1 < |p.1 + c|) :
      (Δ.symmetry k).IsFormNear T₀ (fun q => i (q.1 + c, Δ.part k q.2)) (H 0) p :=
    (Δ.isFormNear_comp hi.isPositive k (hi' _ (max_lt_iff.1 hp).2)
      (hθi _ (max_lt_iff.1 hp).1)).translate
  have hfn (k) {c : ℝ} {p : ℝ × (Δ'.slice k).Space} (hp : max ε₁⁻¹ 1 < |c - p.1|) :
      (Δ'.symmetry k).IsFormNear T₀ (fun q => n ((c - q.1)⁻¹, Δ'.part k q.2)) (H 0) p := by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hp
    have h3 := one_pos.trans h2
    rw [inv_lt_comm₀ hε₁ h3, ← abs_inv] at h1
    exact (Δ'.isFormNear_comp hn k (hns' _ ((abs_inv _).trans_lt (inv_lt_one_of_one_lt₀ h2)))
      (hθn _ h1)).comp_inv hθ (sub_ne_zero.1 (abs_pos.1 h3)).symm
  obtain ⟨w₁, hw₁⟩ := hLp.exists_orientingForm (S := Δ.symmetry) (S' := Δ'.symmetry) hθ
    (fun k => ⟨max ρ₁ 1, fun p hp => hfi k (c := -(3 / 2 + 1)) (lt_abs.2 (.inr (by linarith)))⟩)
    (fun k => ⟨max ε₁⁻¹ 1, fun p hp => (hfn k (c := -1) (lt_abs.2 (.inr (by linarith)))).congr
      (.of_forall fun q => congrArg (fun t => n (t, Δ'.part k q.2)) (by rw [← inv_neg, neg_add']))⟩)
  obtain ⟨w₂, hw₂⟩ := hLp'.exists_orientingForm (S := Δ'.symmetry) (S' := Δ.symmetry) hθ
    (fun k => ⟨max ε₁⁻¹ 1, fun p hp => hfn k (lt_abs.2 (.inl (by linarith)))⟩)
    (fun k => ⟨max ρ₁ 1, fun p hp => hfi k (lt_abs.2 (.inl (by linarith)))⟩)
  obtain ⟨N₁, hN₁, hN₁'⟩ := hLc _ hθ hθE w₁ hw₁
  obtain ⟨N₂, hN₂, hN₂'⟩ := hLc' _ hθ hθE' w₂ hw₂
  -- the composite
  obtain ⟨k, l, hk⟩ := TorusRing.exists_isRingSymmetry hG
  have key := hZ.sum_mul_sub_one_mem_range_boundary hΨ hi hrF hcol hdiv
    (fun k => (Δ'.group_eq k).trans (congrArg _ (Set.ext fun x => Set.ext_iff.1 hO' (Δ'.part k x))))
    hk (by simp) (fun _ => hreg.ge trivial) (ξ := fun _ => ⟨0, 1, 0, 0⟩)
    ((isPlain_plainBundle G.toMetricBundle).isSmooth_iff.2 hGi) (fun _ => ⟨norm_of_eq rfl, rfl⟩)
    hns hnt hna hnp hni (b := 3 / 2 + 1) (by norm_num) hK hH hθ hθ' hθi' hθr' hLp hLp' hw₁ hw₂
    hN₁ hN₂
  obtain ⟨_, _, h1⟩ := hr.isCountedBy hρ
  exact exists_countHom_eq_add hr.isSignedBy hr'.isSignedBy (by
    rcases FurtherProofs.InstantonKnot.lineSign_eq_one_or with h | h <;> simp [h])
    (h1.hasEntries hr.isSignedBy hr.isSignedBy) hN₁' hN₂' key hx

end FarTopology.Excision
