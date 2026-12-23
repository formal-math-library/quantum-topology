/-
Knots whose groups have commensurable peripheral subgroups.
-/
import Canon.Lemmas.Knot.ConormalR3.Proofs.PeripheralSubgroup
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Rigidity
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.CompactSupport
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Knots whose groups have commensurable peripheral subgroups

An isomorphism of the groups of two knots, such that a power of the loops on the boundary torus of a
tube of the one is conjugate to loops on a torus of the other, carries a conjugate of the one
peripheral subgroup onto the other.  It then comes from a homeomorphism of the exteriors, by
Waldhausen's theorem, and the knots agree up to mirror images, by the theorem of Gordon and Luecke.

## Main results

* `Knot.Tube.coarseEquivalent_of_commensurable`: the statement for knots of the 3-sphere.
* `Knot.ambientIsotopic_or_mirror_of_commensurable`: the statement for knots of Euclidean space.
-/

open Set Metric Topology FundamentalGroup
open scoped Manifold
open Canon (Torus torusBaseClass)

/-- Let `A` and `B` be free abelian subgroups of rank two that contain what commutes with a
subgroup of this kind.  If a conjugate of `B` has its `n`-th powers in `A`, then it is `A`. -/
theorem Subgroup.map_conj_eq_of_pow_mem {G : Type*} [Group G] {A B : Subgroup G}
    (eA : A ≃* Multiplicative (ℤ × ℤ)) (eB : B ≃* Multiplicative (ℤ × ℤ))
    (hA : ∀ S ≤ A, Nonempty (S ≃* Multiplicative (ℤ × ℤ)) → ∀ c, (∀ s ∈ S, Commute c s) → c ∈ A)
    (hB : ∀ c, (∀ b ∈ B, Commute c b) → c ∈ B) {g : G} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ b ∈ B, g * b ^ n * g⁻¹ ∈ A) : B.map (MulAut.conj g).toMonoidHom = A := by
  have hcomm : ∀ {S : Subgroup G}, S ≃* Multiplicative (ℤ × ℤ) → ∀ a ∈ S, ∀ b ∈ S, Commute a b :=
    fun {S} e a ha b hb => by
      have h : (⟨a, ha⟩ : S) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
        e.injective (by rw [map_mul, map_mul, mul_comm])
      exact congrArg Subtype.val h
  let f : Multiplicative (ℤ × ℤ) →* G := (MulAut.conj g).toMonoidHom.comp
    ((B.subtype.comp eB.symm.toMonoidHom).comp (powMonoidHom n))
  have hf : Function.Injective f :=
    (MulAut.conj g).injective.comp ((Subtype.val_injective.comp eB.symm.injective).comp
      (pow_left_injective hn))
  have hle : ∀ b ∈ B, g * b * g⁻¹ ∈ A := fun b hb => by
    refine hA f.range ?_ ⟨(MonoidHom.ofInjective hf).symm⟩ _ ?_
    · rintro _ ⟨x, rfl⟩
      simpa [f] using h _ (eB.symm x).2
    · rintro _ ⟨x, rfl⟩
      exact (hcomm eB b hb _ (eB.symm (x ^ n)).2).map (MulAut.conj g)
  refine le_antisymm ?_ fun a ha => ⟨g⁻¹ * a * g, hB _ fun b hb => ?_, by simp [mul_assoc]⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hle b hb
  · have := (hcomm eA a ha _ (hle b hb)).map (MulAut.conj g⁻¹)
    simpa [mul_assoc] using this

/-- Every automorphism of the group of the torus comes from a homeomorphism. -/
theorem Canon.exists_homeomorph_torus_of_mulEquiv
    (β : FundamentalGroup Torus 1 ≃* FundamentalGroup Torus 1) :
    ∃ (L : Torus ≃ₜ Torus) (hL : (L : C(Torus, Torus)) 1 = 1),
      ∀ α, mapOfEq (L : C(Torus, Torus)) hL α = β α := by
  obtain ⟨a, c, h1⟩ := exists_eq_torusBaseClass (β (torusBaseClass 1 0))
  obtain ⟨b, d, h2⟩ := exists_eq_torusBaseClass (β (torusBaseClass 0 1))
  obtain ⟨A, C, h3⟩ := exists_eq_torusBaseClass (β.symm (torusBaseClass 1 0))
  obtain ⟨B, D, h4⟩ := exists_eq_torusBaseClass (β.symm (torusBaseClass 0 1))
  have hβ (p q : ℤ) : β (torusBaseClass p q) =
      torusBaseClass (a * p + b * q) (c * p + d * q) := by
    refine (map_torusBaseClass β.toMonoidHom p q).trans ?_
    show β (torusBaseClass 1 0) ^ p * β (torusBaseClass 0 1) ^ q = _
    rw [h1, h2, torusBaseClass_zpow, torusBaseClass_zpow, torusBaseClass_mul]
    congr 1 <;> ring
  obtain ⟨e1, e2⟩ := torusBaseClass_inj.1 ((hβ A C).symm.trans (β.symm_apply_eq.1 h3).symm)
  obtain ⟨e3, e4⟩ := torusBaseClass_inj.1 ((hβ B D).symm.trans (β.symm_apply_eq.1 h4).symm)
  obtain ⟨L, hL, hLβ⟩ := Knot.GenusOneFibred.exists_homeomorph_torus a b c d
    (.of_mul_eq_one (A * D - B * C) (by
      linear_combination (c * B + d * D) * e1 + e4 - (c * A + d * C) * e3))
  refine ⟨L, hL, fun α => ?_⟩
  obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass α
  rw [hLβ, hβ]

namespace Knot

section Sphere

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Two knots that are no unknots are coarsely equivalent when an isomorphism of their groups
carries the loops on the boundary torus of a tube onto those of a tube of the other. -/
theorem Tube.coarseEquivalent_of_map_closure (T : Tube K) (T' : Tube K')
    (hU : ¬ Canon.IsUnknotInSphere K.carrier) (hU' : ¬ Canon.IsUnknotInSphere K'.carrier)
    (φ : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup K'.complement (T'.basePoint 0))
    (hφ : (Subgroup.closure {T.meridianClass 0, T.parallelClass 0}).map φ.toMonoidHom =
      Subgroup.closure {T'.meridianClass 0, T'.parallelClass 0}) :
    CoarseEquivalent K.carrier K'.carrier := by
  obtain ⟨j, hj⟩ := GenusOneFibred.exists_mulEquiv_torusLoop T
  obtain ⟨j', hj'⟩ := GenusOneFibred.exists_mulEquiv_torusLoop T'
  have hσ := T.isTube_solidTorus
  have hσ' := T'.isTube_solidTorus
  let f := mapOfEq hσ.torusToCompl (x := 1) rfl
  let f' := mapOfEq hσ'.torusToCompl (x := 1) rfl
  have hf : f.range =
      (Subgroup.closure {T.meridianClass 0, T.parallelClass 0}).map j.toMonoidHom := by
    rw [Canon.range_eq_closure_torusBaseClass, MonoidHom.map_closure, image_pair]
    exact congrArg₂ (fun a b => Subgroup.closure {a, b}) (hj 1 0).symm (hj 0 1).symm
  have hf' : f'.range =
      (Subgroup.closure {T'.meridianClass 0, T'.parallelClass 0}).map j'.toMonoidHom := by
    rw [Canon.range_eq_closure_torusBaseClass, MonoidHom.map_closure, image_pair]
    exact congrArg₂ (fun a b => Subgroup.closure {a, b}) (hj' 1 0).symm (hj' 0 1).symm
  have hinj {σ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Canon.IsTube σ)
      (h' : ¬ Canon.IsUnknotInSphere (Canon.tubeCore σ)) :
      Function.Injective (mapOfEq h.torusToCompl (x := 1) rfl) := fun a b hab =>
    injective_map_boundaryTorus_compl h h' _ (fun _ => rfl) 1 (by
      simpa [mapOfEq_apply] using hab)
  have hi : Function.Injective f := hinj hσ (by rwa [T.tubeCore_solidTorus])
  have hi' : Function.Injective f' := hinj hσ' (by rwa [T'.tubeCore_solidTorus])
  let Φ := (j.symm.trans φ).trans j'
  have hΦ : f.range.map Φ.toMonoidHom = f'.range := by
    rw [hf, hf', ← hφ, Subgroup.map_map, Subgroup.map_map]
    exact congrArg (Subgroup.map · _) (MonoidHom.ext fun a => by simp [Φ])
  let β : FundamentalGroup Torus 1 ≃* FundamentalGroup Torus 1 :=
    ((MonoidHom.ofInjective hi).trans ((Φ.subgroupMap f.range).trans
      (MulEquiv.subgroupCongr hΦ))).trans (MonoidHom.ofInjective hi').symm
  have hβ (α) : f' (β α) = Φ (f α) :=
    congrArg Subtype.val ((MonoidHom.ofInjective hi').apply_symm_apply _)
  obtain ⟨L, hL, hLβ⟩ := Canon.exists_homeomorph_torus_of_mulEquiv β
  obtain ⟨e, he⟩ := GenusOneFibred.exists_homeomorph_knotExterior T.isSmoothTube_solidTorus
    T'.isSmoothTube_solidTorus hσ hσ' L hL Φ fun α => by
      rw [hLβ]
      exact (hβ α).symm
  have hGL := Canon.GordonLuecke.areHomeoEquivalent_of_exteriorHomeomorph
    Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved hσ hσ' e (by
      rw [← range_comp, show e ∘ hσ.isTubeFamily.boundaryTorus () =
        hσ'.isTubeFamily.boundaryTorus () ∘ L from funext he, L.surjective.range_comp])
  rw [T.tubeCore_solidTorus, T'.tubeCore_solidTorus] at hGL
  exact hGL

/-- Knots of the 3-sphere are coarsely equivalent when an isomorphism of their groups carries the
loops on the boundary torus of a tube to a subgroup that contains a conjugate of the `n`-th powers
of the loops on a torus of the other. -/
theorem Tube.coarseEquivalent_of_commensurable (T : Tube K) (T' : Tube K')
    (θ : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup K'.complement (T'.basePoint 0))
    {g : FundamentalGroup K'.complement (T'.basePoint 0)} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ Subgroup.closure {T'.meridianClass 0, T'.parallelClass 0}, g * p ^ n * g⁻¹ ∈
      (Subgroup.closure {T.meridianClass 0, T.parallelClass 0}).map θ.toMonoidHom) :
    CoarseEquivalent K.carrier K'.carrier := by
  by_cases hU : Canon.IsUnknotInSphere K.carrier
  · have hK : ∀ a b : FundamentalGroup K.complement (T.basePoint 0), Commute a b :=
      commute_of_isUnknotInSphere hU
    have hU' : Canon.IsUnknotInSphere K'.carrier := T'.isUnknotInSphere_of_commute fun a b => by
      simpa using (hK (θ.symm a) (θ.symm b)).map θ
    obtain ⟨f, -, hf⟩ := hU
    obtain ⟨f', -, hf'⟩ := hU'
    refine ⟨f.symm.trans f', ?_⟩
    rw [← hf, ← hf', ← image_comp]
    exact image_congr fun x _ => by simp
  have hU' : ¬ Canon.IsUnknotInSphere K'.carrier := fun hU' => by
    have hK : ∀ a b : FundamentalGroup K'.complement (T'.basePoint 0), Commute a b :=
      commute_of_isUnknotInSphere hU'
    exact hU (T.isUnknotInSphere_of_commute fun a b => by
      simpa using (hK (θ a) (θ b)).map θ.symm)
  obtain ⟨⟨e⟩, hc⟩ := T.mem_closure_of_commute hU
  obtain ⟨⟨e'⟩, hc'⟩ := T'.mem_closure_of_commute hU'
  have hmap := Subgroup.map_conj_eq_of_pow_mem ((θ.subgroupMap _).symm.trans e) e'
    (fun S hS ⟨f⟩ c hcS => ⟨θ.symm c, hc (S.map θ.symm.toMonoidHom) (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hS hs
      simpa using ha) ⟨(θ.symm.subgroupMap S).symm.trans f⟩ _ (by
      rintro _ ⟨s, hs, rfl⟩
      exact (hcS s hs).map θ.symm), θ.apply_symm_apply c⟩)
    (fun c hcS => hc' _ le_rfl ⟨e'⟩ c hcS) hn h
  exact T.coarseEquivalent_of_map_closure T' hU hU' (θ.trans (MulAut.conj g).symm)
    ((Subgroup.map_map _ _ _).symm.trans
      ((Subgroup.map_symm_eq_iff_map_eq _ (e := MulAut.conj g)).2 hmap))

end Sphere

/-- The inverse stereographic projection carries the group of a knot of space, with the meridian and
the parallel of a tube, to that of the image in the sphere. -/
theorem Tube.exists_mulEquiv_toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) :
    ∃ i : FundamentalGroup K.complement (T.basePoint 0) ≃*
        FundamentalGroup K.toSphere.complement (T.toSphere.basePoint 0),
      i (T.meridianClass 0) = T.toSphere.meridianClass 0 ∧
        i (T.parallelClass 0) = T.toSphere.parallelClass 0 := by
  have hAC : ∀ y, stereoInv y ∈ K.toSphere.carrier ↔ y ∈ K.carrier := fun y => by
    rw [Link.carrier_toSphere, stereoInv_injective.mem_set_image]
  have hpole : spherePole ∉ K.toSphere.carrier := by
    rw [Link.carrier_toSphere]
    exact fun ⟨w, _, e⟩ => stereoInv_ne_spherePole w e
  have : PathConnectedSpace ↥(K.toSphere.carrier)ᶜ := K.toSphere.pathConnectedSpace_complement_knot
  let ι : C(↥(K.carrierᶜ), ↥(K.toSphere.carrier)ᶜ) :=
    ⟨fun y => ⟨stereoInv y, fun h => y.2 ((hAC y).1 h)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨MulEquiv.ofBijective (FundamentalGroup.map ι (T.basePoint 0))
    (map_bijective_of_coe_eq_stereoInv K.toSphere.isClosed_carrier hpole hAC ι (fun _ => rfl) _),
    rfl, rfl⟩

namespace Link

/-- Isotopic links of space have ambient isotopic images. -/
theorem skeinAmbientIsotopic_carrier {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : Skein.AmbientIsotopic (𝓡 3) L.carrier L'.carrier := by
  obtain ⟨ψ, hψ, h0, h1, hK⟩ := h.exists_diffeomorph_family
  exact FurtherNotions.KirbyIsotopy.ambientIsotopic_iff_exists_isCompactlySupportedIsotopy.2
    ⟨ψ, ⟨hψ, h0, hK⟩, image_carrier_eq_of_forall h1⟩

variable {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Knots of space whose images in the sphere are ambient isotopic are ambient isotopic. -/
theorem ambientIsotopic_of_toSphere (h : AmbientIsotopic K.toSphere.carrier K'.toSphere.carrier) :
    Skein.AmbientIsotopic (𝓡 3) K.carrier K'.carrier := by
  rcases isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere h with h | h
  · exact skeinAmbientIsotopic_carrier h
  · have := skeinAmbientIsotopic_carrier h
    rwa [show K.reverse.carrier = K.carrier from carrier_reorient _ _] at this

/-- Knots of space whose images in the sphere are coarsely equivalent are ambient isotopic, up to
the mirror image. -/
theorem ambientIsotopic_or_mirror_of_coarseEquivalent
    (h : CoarseEquivalent K.toSphere.carrier K'.toSphere.carrier) :
    Skein.AmbientIsotopic (𝓡 3) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic (𝓡 3) K.mirror.carrier K'.carrier := by
  obtain ⟨f, hf⟩ := h
  have hf' : f.symm '' K'.toSphere.carrier = K.toSphere.carrier := by
    rw [← hf, ← image_comp]
    simp
  rcases Canon.areIsotopic_refl_or_trans_sphereFlip f.symm with hi | hi
  · exact .inl (ambientIsotopic_of_toSphere
      (Canon.AreAmbientIsotopic.ambientIsotopic ⟨_, hi, hf'⟩)).symm
  · refine .inr (ambientIsotopic_of_toSphere
      (Canon.AreAmbientIsotopic.ambientIsotopic ⟨_, hi, ?_⟩)).symm
    rw [LinkPoly.MortonCromwell.toSphere_mirror,
      StandardForms.KnotEncodings.carrier_sphereMirror, ← hf', ← image_comp]
    rfl

end Link

/-- **Knots of Euclidean space whose groups have commensurable peripheral subgroups agree up to the
mirror image**: an isomorphism of the knot groups is given that carries the loops on the boundary
torus of a tube to a subgroup that contains a conjugate of the `n`-th powers of the loops on a torus
of the other knot. -/
theorem ambientIsotopic_or_mirror_of_commensurable
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) (T' : Tube K')
    (θ : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup K'.complement (T'.basePoint 0))
    {g : FundamentalGroup K'.complement (T'.basePoint 0)} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ Subgroup.closure {T'.meridianClass 0, T'.parallelClass 0}, g * p ^ n * g⁻¹ ∈
      (Subgroup.closure {T.meridianClass 0, T.parallelClass 0}).map θ.toMonoidHom) :
    Skein.AmbientIsotopic (𝓡 3) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic (𝓡 3) K.mirror.carrier K'.carrier := by
  obtain ⟨i, him, hip⟩ := T.exists_mulEquiv_toSphere
  obtain ⟨i', him', hip'⟩ := T'.exists_mulEquiv_toSphere
  refine Link.ambientIsotopic_or_mirror_of_coarseEquivalent
    (T.toSphere.coarseEquivalent_of_commensurable T'.toSphere ((i.symm.trans θ).trans i') hn
      (g := i' g) fun p hp => ?_)
  rw [← him', ← hip', ← image_pair i', ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨a, ha, hb⟩ := h q hq
  refine ⟨i a, ?_, (congrArg (fun x => i' (θ x)) (i.symm_apply_apply a)).trans
    ((congrArg i' hb).trans (by simp only [map_mul, map_pow, map_inv]; rfl))⟩
  rw [← him, ← hip, ← image_pair i, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure]
  exact ⟨a, ha, rfl⟩

end Knot
