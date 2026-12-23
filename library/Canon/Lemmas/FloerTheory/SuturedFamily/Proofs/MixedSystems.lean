/-
A system of a balanced diagram as one system of a capping that links no further generators.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemTransfer
import Canon.Lemmas.FloerTheory.SuturedFamily.CappedGroup

/-!
# Systems of cappings that keep the linked generators

On each class of linked generators the ratio of two systems is a sign of the domains, changed at
the generators.  On a capping that links no further generators these signs of the domains, one
for each class, are together a sign of all capped classes, so one capped system has the
homology of the given system.

## Main results

* `FarFloer.Sutured.exists_linked_sign`: the sign of the domains on one class of linked
  generators.
* `FarFloer.Sutured.exists_weighted_system_of_linked`: one capped system with the signs.
* `FarFloer.Sutured.exists_capped_system_of_linked`: the capped system with the homology.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- **The sign of the domains at one generator.**  A multiplicative sign of the classes that is
one on loops with domain zero is, between the generators linked to one of them, an additive sign
of the domain, changed at the generators. -/
theorem exists_linked_sign (hD : 0 < D.size) {K : Set D.Surface} (hK : IsCompact K)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    {χ : ∀ ⦃x y : D.Generator⦄,
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → ℤˣ}
    (hmul : ∀ ⦃x y z : D.Generator⦄
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hconst : ∀ (x : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      (F : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), F q = 0) → χ φ = 1)
    (x : D.Generator) :
    ∃ (G : (↥(offCurves (range ∘ D.lower) (range ∘ D.upper)) → ℤ) → ℤˣ)
      (k : D.Generator → ℤˣ), (∀ f f', G (f + f') = G f * G f') ∧
      ∀ (y z : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1)
        (F : D.Surface → ℤ),
        Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
        χ φ = k y * k z * G fun p => F p := by
  classical
  have : NeZero D.size := ⟨hD.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  set U := offCurves (range ∘ D.lower) (range ∘ D.upper)
  -- domains vanish off the compact set
  have hvanish : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
      {F : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
      ∀ q ∈ U, q ∉ K → F q = 0 := fun hF q hq hqK =>
    Based.domain_eq_zero_of_mem_outerRegions hF (hout q hqK hq)
  obtain ⟨S, g, hg, hS, hread⟩ := Signs.exists_loop_sign hmul (U := U) x (hconst x)
  obtain ⟨w, hw, hwK⟩ : ∃ w ∈ U, w ∉ K := by
    obtain ⟨w, -, hw⟩ := not_subset.1 fun hsub =>
      D.not_isCompact_connectedComponent (Classical.arbitrary _) (((hK.union
        ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
          (D.isCompact_iUnion_range D.isCurveFamily_upper))).of_isClosed_subset
        isClosed_connectedComponent hsub))
    exact ⟨w, fun hm => hw (Or.inr hm), fun hm => hw (Or.inl hm)⟩
  obtain ⟨G, hG, -, hGS, -⟩ := Signs.exists_common_extension S ⊥ g (fun _ => 1) hg
    (fun _ _ => (one_mul 1).symm) fun f b k hk => by
    obtain ⟨φ, F, hF, hFf, hφ⟩ := hS f
    simp only [AddSubgroup.mem_bot.1 b.2, Pi.zero_apply, sub_zero, ← hFf] at hk
    have hk2 : (2 : ℤ) ∣ k := by simpa [hvanish hF w hw hwK] using hk ⟨w, hw⟩
    have heven : ∀ q ∈ U, F q = 2 * (F q / 2) := fun q hq =>
      (Int.mul_ediv_cancel' (by simpa using dvd_add (hk ⟨q, hq⟩) hk2)).symm
    -- the loop is twice the loop of half the domain
    obtain ⟨ψ, hψ⟩ := exists_isDomain_half x.2 (hF.congr (g := fun q => 2 * (F q / 2)) heven) hK
      fun q hq hqK => by simp [hvanish hF q hq hqK]
    have hψψ := isDomain_juxtapose x.2 x.2 x.2 hψ hψ
    obtain ⟨ι, -, hι⟩ := Signs.exists_inverse x.2 x.2 (juxtapose ψ ψ)
    have hzero : ∀ {θ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
        {H : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) θ H →
        (∀ q ∈ U, H q = 2 * (F q / 2)) → χ (x := x) (y := x) (juxtapose θ ι) = 1 :=
      fun {θ H} hθ hH => hconst x _ _ (isDomain_juxtapose x.2 x.2 x.2 hθ (hι _ hψψ))
        fun q hq => by simp only [Pi.add_apply, Pi.neg_apply, hH q hq]; ring
    have h1 := hzero hF heven
    have h2 := hzero hψψ fun q _ => by simp only [Pi.add_apply]; ring
    rw [hmul] at h1
    rw [hmul, hmul, Int.units_mul_self, one_mul] at h2
    rw [h2, mul_one] at h1
    exact hφ.symm.trans h1
  obtain ⟨k, hk⟩ := hread G hG hGS
  exact ⟨G, k, hG, hk⟩

open Based in
/-- The hat group of a capped system depends on the path for times in `[0, 1]` only. -/
theorem hatGroup_congr_path {B : BasedDiagram} {A : AnalyticData B} (oB : Systems A)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (h : EqOn J J' (Icc 0 1)) (hJ : A.IsPath J) (hJ' : A.IsPath J') :
    hatGroup oB J = hatGroup oB J' := by
  have hcount : ∀ x y, oB.signedCount J x y (IsHatClass B x y) =
      oB.signedCount J' x y (IsHatClass B x y) := fun x y => by
    refine finsum_congr fun φ => ?_
    rw [unparametrizedModuli_congr h _ _ _ _ φ]
    simp only [Signs.diskSign_congr_path oB h hJ hJ']
  have hdiff : hatSigned oB J = hatSigned oB J' :=
    congrArg (Finsupp.linearCombination ℤ) (funext fun x => finsum_congr fun y =>
      congrArg _ (hcount x y))
  unfold hatGroup CoherentOrientation.signedHomology
  rw [show oB.signedDifferential J (IsHatClass B) univ = _ from hdiff]

open Based in
/-- **One capped system for the signs.**  When a capping links only linked generators, every
system of the diagram has the signs of one capped system. -/
theorem exists_weighted_system_of_linked {K : Set D.Surface} (C : D.Capping K)
    (hC : IsLinkedCapping C) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (h : 0 < D.size) (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    (hreal : RealisesDomains D K) {A : AnalyticData (cappedDiagram C h)}
    (hA : ∀ J : T.Path, A.IsPath (C.pushPath J.1)) (or : T.Orientations) :
    ∃ oC : Systems A, Signs.HasWeightedSigns C h or oC fun _ _ _ => 1 := by
  classical
  have : NeZero D.size := ⟨h.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨o₀⟩ := nonempty_systems A
  obtain ⟨or₀, hsign₀⟩ := exists_system_weighted C hK h hV hout hreal (fun J => hA J) o₀
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  obtain ⟨χ, hratio, hmul, hconst⟩ := Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ hJ => SurfaceFloerData.isTamedPath hJ)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJi hi or₀ or
  set U := offCurves (range ∘ D.lower) (range ∘ D.upper)
  choose G k hG hk using exists_linked_sign h hK hout hmul
    fun x φ F hF h0 => hconst x φ F 0 hF h0
  -- one generator for each class of linked ones
  let s : Setoid D.Generator :=
    ⟨fun y z => Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        y.1 z.1),
      fun y => ⟨(WhitneyPath.classEquiv y.2 y.2).symm (Path.Homotopic.Quotient.refl _)⟩,
      fun {y z} ⟨φ⟩ => ⟨(Signs.exists_inverse y.2 z.2 φ).choose⟩,
      fun {y z v} ⟨φ⟩ ⟨φ'⟩ => ⟨juxtapose φ φ'⟩⟩
  let rep : D.Generator → D.Generator := fun y => (Quotient.mk s y).out
  have hroot : ∀ y, Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (rep y).1 y.1) := fun y => Quotient.mk_out (s := s) y
  let repC : (cappedDiagram C h).Generator → D.Generator := fun y =>
    rep (C.generatorEquiv.symm y)
  let sgn : D.Generator → ℤˣ := fun y => k (rep y) y
  let sgnC : (cappedDiagram C h).Generator → ℤˣ := fun y => sgn (C.generatorEquiv.symm y)
  have hrep : ∀ {y z : (cappedDiagram C h).Generator},
      Nonempty (WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (y : SymmetricProductSpace C.Closed D.size) z) → repC y = repC z := fun {y z} hyz =>
    congrArg Quotient.out (Quotient.sound (s := s) (hC _ _ (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hyz)))
  -- the signs of the domains, read on the capped surface
  set Uc := offCurves (range ∘ C.lower) (range ∘ C.upper)
  have hbase : C.base ∈ Uc := C.base_notMem_circles
  have hoff : ∀ p : D.Surface, p ∈ C.map.source → p ∈ U → C.map p ∈ Uc := fun p hp hpU =>
    (Sheet.mem_offCurves_iff C.carriesCurves hp).1 hpU
  let res : (C.Closed → ℤ) → ↥U → ℤ := fun F p =>
    if (p : D.Surface) ∈ C.map.source then F (C.map p) - F C.base else 0
  have hres : ∀ F F', res (F + F') = res F + res F' := fun F F' => funext fun p => by
    simp only [res, Pi.add_apply]
    split_ifs <;> ring
  have hshift : ∀ {F F' : C.Closed → ℤ} (n : ℤ), (∀ q ∈ Uc, F' q = F q + n) → res F' = res F :=
    fun {F F'} n he => funext fun p => by
      simp only [res]
      split_ifs with hp
      · rw [he _ (hoff p hp p.2), he _ hbase]
        ring
      · rfl
  choose dom hdom using fun (y z : (cappedDiagram C h).Generator)
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (y : SymmetricProductSpace C.Closed D.size) z) => exists_isDomain φ
  obtain ⟨oC, hoC⟩ := Signs.exists_orientation_of_character C.isCurveFamily_lower'
    C.isCurveFamily_upper' C.transverse o₀
    (κ := fun y z φ => sgnC y * sgnC z * G (repC y) (res (dom y z φ)))
    (fun y z v φ φ' => by
      have he : res (dom y v (juxtapose φ φ')) = res (dom y z φ) + res (dom z v φ') := by
        rw [← hres]
        exact hshift 0 fun q hq => (add_zero ((dom y z φ + dom z v φ') q)).symm ▸
          (hdom y v _).eqOn (isDomain_juxtapose y.2 z.2 v.2 (hdom y z φ) (hdom z v φ')) hq
      show _ * _ * G (repC y) _ = _ * _ * G (repC y) _ * (_ * _ * G (repC z) _)
      rw [← hrep ⟨φ⟩, he, hG]
      have hsq : ∀ a b c g g' : ℤˣ, a * c * (g * g') = a * b * g * (b * c * g') := by decide
      exact hsq _ _ _ _ _)
    (fun y z φ φ' F F' n hF hF' he => congrArg (fun t => sgnC y * sgnC z * G (repC y) t)
      (hshift n fun q hq => by
        rw [(hdom y z φ').eqOn hF' hq, (hdom y z φ).eqOn hF hq, he q hq]))
  -- the given system has the signs of the capped one
  have hw : Signs.HasWeightedSigns C h or oC fun _ _ _ => 1 := by
    intro J y z φ hφ u hu φ' hu'
    obtain ⟨-, hW, hcls, hol⟩ := id hu
    have hus := C.forall_mem_source hV hout J hW hol (hcls.symm ▸ hφ)
    obtain ⟨-, hW', hcls', -⟩ := id hu'
    obtain ⟨F, hF⟩ := exists_isDomain φ
    have hval : res (dom _ _ φ') = fun p : ↥U => F p := funext fun p => by
      simp only [res]
      split_ifs with hp
      · have hcap : ∀ q ∈ Uc, dom _ _ φ' q = C.extend F q := fun q hq =>
          C.domain_image_eq hW hus (fun t => Stab.pushDisk_apply hus t) hW'
            (hcls.symm ▸ hF) (hcls'.symm ▸ hdom _ _ φ') hq
        rw [hcap _ (hoff p hp p.2), hcap _ hbase, C.extend_map F hp,
          C.extend_of_notMem F C.base_notMem, sub_zero]
      · exact (domain_eq_zero_of_mem_outerRegions hF
          (hout p (fun hm => hp (C.subset_source hm)) p.2)).symm
    have hyz : rep z = rep y := (congrArg Quotient.out (Quotient.sound (s := s) ⟨φ⟩)).symm
    rw [Signs.diskSign_eq_mul_of_hasSignRatio (hratio φ), hsign₀ J y z φ hφ u hu φ' hu',
      Signs.diskSign_eq_mul_of_hasSignRatio (hoC φ'), hk (rep y) y z φ F (hroot y) hF, hval]
    simp only [sgnC, sgn, repC, Equiv.symm_apply_apply, hyz, Units.val_one, one_mul]
    rfl
  exact ⟨oC, hw⟩

open Based in
/-- **The group of the capped signs.**  A system with the signs of a capped one has its hat group
at paths with finitely many counted orbits. -/
theorem nonempty_homology_equiv_hatGroup_of_weighted {K : Set D.Surface} {C : D.Capping K}
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {h : 0 < D.size} (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    {A : AnalyticData (cappedDiagram C h)} {or : T.Orientations} {oC : Systems A}
    (hw : Signs.HasWeightedSigns C h or oC fun _ _ _ => 1) (J : T.Path)
    (hJ : A.IsPath (C.pushPath J.1))
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (he : EqOn J₁ (C.pushPath J.1) (Icc 0 1)) (hJ₁ : A.IsPath J₁)
    (hfin : ∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) :
    Nonempty (T.homology J or univ ≃+ hatGroup oC J₁) := by
  let E : ∀ y z, Signs.HatOrbit (D := cappedDiagram C h) J₁ y z ≃
      Signs.HatOrbit (D := cappedDiagram C h) (C.pushPath J.1) y z := fun y z =>
    Equiv.sigmaCongrRight fun t =>
      Equiv.setCongr (unparametrizedModuli_congr he _ _ _ _ t.1)
  have hfin' : ∀ y z, Finite (Signs.HatOrbit (D := cappedDiagram C h) (C.pushPath J.1) y z) :=
    fun y z => have := hfin y z; Finite.of_equiv _ (E y z)
  obtain ⟨e₁⟩ := Signs.nonempty_homology_equiv_weighted C h or oC (fun _ _ _ => 1) hK hV hout
    hw J hfin'
  obtain ⟨g⟩ := nonempty_hatGroup_equiv_weighted oC oC (J := C.pushPath J.1)
    (fun _ _ _ _ => rfl) hfin'
  rw [hatGroup_congr_path oC he hJ₁ hJ]
  exact ⟨e₁.trans g.symm⟩

open Based in
/-- **A system from one capped system.**  When a capping links only linked generators, every
system of the diagram has the homology of one capped system, at paths with finitely many counted
orbits. -/
theorem exists_capped_system_of_linked {K : Set D.Surface} (C : D.Capping K)
    (hC : IsLinkedCapping C) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (h : 0 < D.size) (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    (hreal : RealisesDomains D K) {A : AnalyticData (cappedDiagram C h)}
    (hA : ∀ J : T.Path, A.IsPath (C.pushPath J.1)) (or : T.Orientations) :
    ∃ oC : Systems A, ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
      (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
      Nonempty (T.homology J or univ ≃+ hatGroup oC J₁) :=
  let ⟨oC, hw⟩ := exists_weighted_system_of_linked C hC h hK hV hout hreal hA or
  ⟨oC, fun J _ he hJ₁ hfin =>
    nonempty_homology_equiv_hatGroup_of_weighted hK hV hout hw J (hA J) he hJ₁ hfin⟩

end FarFloer.Sutured

end
