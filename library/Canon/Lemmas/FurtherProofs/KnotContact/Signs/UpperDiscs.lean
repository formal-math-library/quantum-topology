/-
Rigid discs of the upper link of a cobordism, carried back, are signed marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PulledBackProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PuncturePotentials
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RigidDiscs

/-!
# Upper discs

The discs of the upper link of a cobordism are carried back by the diffeomorphism to discs on the
cone of the lower link.  Their linearised equations are the same, so rigid ones are signed marked
discs.

## Main results

* `KnotContact.FramedTarget.HasInvariantEnds.pullBack`, `KnotContact.IsDisc.carryBack`: maps and
  discs for a target that is carried back.
* `KnotContact.Cobordism.exists_isSigned_upper`: rigid discs of the upper link.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (IsFamily Target isFamily_cylindricalTargets punctured)
open Gluing (MarkedDisc)

variable {k : ℕ} {x : Fin k → ℝ} {r : Vec} {F : FramedTarget}
  (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- The frames of a pulled back target are invariant near the ends of a map if those of the target
are near the ends of the lifted map. -/
theorem FramedTarget.HasInvariantEnds.pullBack {κ : Option (Fin k) → ℝ} {u U : ℂ → Phase}
    {V : Fin k → ℂ → Phase} (h : F.HasInvariantEnds x u U V r κ)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) :
    (F.pullBack (cotangentLift φ)).HasInvariantEnds x (fun z => cotangentLift φ.symm (u z))
      (fun w => cotangentLift φ.symm (U w)) (fun i w => cotangentLift φ.symm (V i w)) r κ := by
  have hφ (y : Phase) := Compactness.cotangentLift_apply_symm φ y
  have hi := isInvertible_fderiv_cotangentLift φ
  have hr {y w : Phase} (hw : fderiv ℝ (cotangentLift φ) (cotangentLift φ.symm y) w ∈
      range (F.boundary y)) :
      w ∈ range ((F.pullBack (cotangentLift φ)).boundary (cotangentLift φ.symm y)) := by
    obtain ⟨e, he⟩ := hw
    refine ⟨e, (hi _).inverse_apply_eq.2 ?_⟩
    rw [hφ]
    exact he
  have hF {y : Phase} {G : Phase → Vec →L[ℝ] Phase} (h : F.frame y = G y) :
      (F.pullBack (cotangentLift φ)).frame (cotangentLift φ.symm y) =
        (fderiv ℝ (cotangentLift φ) (cotangentLift φ.symm y)).inverse.comp
          (G (cotangentLift φ (cotangentLift φ.symm y))) := by
    rw [hφ, ← h]
    change (fderiv ℝ (cotangentLift φ) (cotangentLift φ.symm y)).inverse.comp
      (F.frame (cotangentLift φ (cotangentLift φ.symm y))) = _
    rw [hφ]
  refine ⟨h.ne_zero, fun i => (h.isCylinderMap i).lift _, h.isCylinderMap_top.lift _, fun i => ?_,
    ?_, fun s hs => hr ?_, fun s hs => hr ?_⟩
  · obtain ⟨G, R, hG, hR⟩ := h.exists_frame i
    exact ⟨_, R, hG.pullBack φ, fun w hw hw' => hF (hR w hw hw')⟩
  · obtain ⟨G, R, hG, hR, hr⟩ := h.exists_frame_top
    refine ⟨_, R, hG.pullBack φ, fun w hw hw' => hF (hR w hw hw'), fun θ hθ => ?_⟩
    refine (FramedTarget.inverse_pullBack_frame φ (F := { F with frame := G }) _ _).trans ?_
    rw [fderiv_cotangentLift_radial, hφ]
    exact hr θ hθ
  · have h1 := FramedTarget.fderiv_comp_lift φ (x := x)
      ((contDiff_cotangentLift φ.symm).comp_contDiffOn hu) (z := s) ⟨(Complex.ofReal_im s).ge,
        fun i hi => hs i (Complex.ofReal_injective hi)⟩ 1
    simp only [Function.comp_apply, hφ] at h1
    exact h1 ▸ h.deriv_mem s hs
  · rw [fderiv_cotangentLift_radial, hφ]
    exact h.radial_mem s hs

/-- A disc is carried back by the lift of a diffeomorphism. -/
theorem IsDisc.carryBack {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {u U : ℂ → Phase}
    {V : Fin k → ℂ → Phase} {κ : ℝ} {κ' : Fin k → ℝ} (hu : IsDisc L J x u U V)
    (hU : IsCylinderMap U κ) (hV : ∀ i, IsCylinderMap (V i) (κ' i)) :
    IsDisc (cotangentLift φ ⁻¹' L) (pullBack (cotangentLift φ) J) x
      (fun z => cotangentLift φ.symm (u z)) (fun w => cotangentLift φ.symm (U w))
      fun i w => cotangentLift φ.symm (V i w) := by
  have hs : ContDiffOn ℝ ∞ (fun z => cotangentLift φ.symm (u z)) (puncturedHalf x) :=
    (contDiff_cotangentLift φ.symm).comp_contDiffOn hu.contDiffOn
  refine ⟨hu.strictMono, hs, fun z hz => cotangentLift_snd_ne_zero _ (hu.fibre_ne_zero z hz),
    fun z hz => Compactness.fderiv_cotangentLift_injective φ (cotangentLift φ.symm (u z)) ?_,
    fun s hs => ?_, ?_, fun i => ?_⟩
  · rw [map_add, fderiv_pullBack_apply, FramedTarget.fderiv_comp_lift φ hs hz,
      FramedTarget.fderiv_comp_lift φ hs hz, map_zero]
    simpa only [Compactness.cotangentLift_apply_symm] using hu.holomorphic z hz
  · simpa only [mem_preimage, Compactness.cotangentLift_apply_symm] using hu.boundary s hs
  · obtain ⟨R, -, h⟩ := hu.exists_contDiffOn_exp 0 (σ := 1) (by simp)
    exact hu.asymptotic_top.lift φ.symm hU (.inl rfl) h
  · obtain ⟨R, -, h⟩ := hu.exists_contDiffOn_exp (x i) (σ := -1) (by simp)
    exact (hu.asymptotic i).lift φ.symm (hV i) (.inr rfl) h

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The boundary spaces of the upper link, carried back, are those of the lower link. -/
theorem range_boundary_upper (hp : ∀ s, K₀ 0 s ≠ p₀) {y : Phase}
    (hy : y ∈ conormalCone K₀ ∪ fibreCone p₀) :
    range (((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)).boundary y) =
      range (linkFrame K₀ p₀ y) := by
  have hp₁ : ∀ s, K₁ 0 s ≠ p₁ := fun s h =>
    hp s (C.map.injective ((C.map_knot s).trans (h.trans C.map_point.symm)))
  obtain ⟨V₀⟩ := nonempty_linkField hp
  obtain ⟨V₁⟩ := nonempty_linkField hp₁
  have hy' := (Set.ext_iff.1 C.preimage_union y).2 hy
  have hi := (isInvertible_fderiv_cotangentLift C.map y).inverse.bijective.injective
  refine range_eq_of_forall_mem (hi.comp (injective_linkFrame hp₁ hy')) (injective_linkFrame hp hy)
    fun e => ?_
  obtain ⟨e', he⟩ := (V₁.range_linkFrame hy').le ⟨e, rfl⟩
  have h1 := C.inverse_frame_mem V₀ V₁ hy e'
  rw [he] at h1
  exact (V₀.range_linkFrame hy).ge h1

/-- **Rigid discs of the upper link**, carried back to the cobordism, are signed marked discs. -/
theorem exists_isSigned_upper (D : LinkDisc K₁ p₁ J₁) (h : HasMorseLinkChords K₁ p₁)
    (hreg : D.IsRegular) (hdim : D.dimension = 1) {top : EndOperator}
    {E : Fin D.arity → EndOperator} (htop : IsCapping J₁ D.top top)
    (hE : ∀ i, bif D.isPositive i then IsCocapping J₁ (D.chord i) (E i)
      else IsCapping J₁ (D.chord i) (E i)) {σ : ℤˣ}
    (hσ : (linkTarget K₁ p₁ J₁).HasSign D.puncture D.toFun (D.top.radial J₁)
      ((linkTarget K₁ p₁ J₁).symmetryFields D.puncture D.toFun) top E σ)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {𝒯 : Set Target}
    {T : Target} (hT : T ∈ 𝒯) (hTJ : EqOn T.acs (pullBack (cotangentLift C.map) J₁) punctured) :
    ∃ M : MarkedDisc D.arity 3, M.target = T ∧ M.point = D.puncture ∧
      (∀ z, M.map z = cotangentLift C.map.symm (D.toFun z)) ∧
        M.IsRegular 𝒯 (conormalCone K₀ ∪ fibreCone p₀) N ∧
          M.IsSigned ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) (D.top.radial J₁) top E
            σ := by
  let F := linkTarget K₁ p₁ J₁
  let F' := F.pullBack (cotangentLift C.map)
  let x := D.puncture
  let r := D.top.radial J₁
  let v : ℂ → Phase := fun z => cotangentLift C.map.symm (D.toFun z)
  have hp : ∀ s, K₀ 0 s ≠ p₀ := fun s hs => h.notMem s (by rw [← C.map_knot, hs, C.map_point])
  have hgv : (fun z => cotangentLift C.map (v z)) = D.toFun :=
    funext fun z => Compactness.cotangentLift_apply_symm C.map _
  have hF : F.IsComplex := isComplex_linkTarget D.cylindrical
  have hu := D.isDisc.carryBack C.map (D.top.isCylinderMap false) fun i =>
    (D.chord i).isCylinderMap (D.isPositive i)
  rw [C.preimage_union] at hu
  have hB : ∀ z : ℂ, (∀ i, z ≠ x i) → F'.potential v z = F.potential D.toFun z := fun z hz => by
    rw [← hgv]
    exact FramedTarget.pullBack_potential C.map hF hu.contDiffOn hu.fibre_ne_zero hu.holomorphic hz
  have hb : F'.boundaryFrame v = F.boundaryFrame D.toFun := by
    rw [← hgv]
    exact funext (FramedTarget.pullBack_boundaryFrame C.map)
  have he : F'.endVariation x v = F.endVariation x D.toFun := by
    rw [← hgv]
    exact FramedTarget.pullBack_endVariation C.map hu.contDiffOn
  have hsym : F'.symmetries x v 3 = F.symmetryFields x D.toFun := by
    rw [← hgv, FramedTarget.pullBack_symmetries C.map hu.contDiffOn]
    funext i
    fin_cases i <;> rfl
  have hi : (F'.problem x v r).HasIndex 3 := by
    have h1 := D.hasIndex h
    rw [hdim] at h1
    exact FramedTarget.hasIndex_congr_problem hb hB he h1
  obtain ⟨n, ρ, f, hn, hf, hQ, hS, hR⟩ := IsDisc.exists_markedDisc (F := F') hu
    (C.isTame_upper D.cylindrical hp).1
    ((D.hasInvariantEnds h.notMem).pullBack C.map D.contDiffOn) hi
    (FramedTarget.isRegular_congr_problem hb hB he hreg) hN
    (fun y hy => (hN.ker_fderiv_eq hp hy).trans
      (SetLike.coe_injective (C.range_boundary_upper hp hy).symm))
    (IsFamily.pullBack C.map (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩)
      (isFamily_cylindricalTargets D.cylindrical) one_pos) (.refl _) rfl hT hTJ
  obtain rfl : n = 3 := by exact_mod_cast hn
  refine ⟨⟨T, x, v, ρ, f⟩, rfl, rfl, fun _ => rfl, ⟨hS, hR⟩, hTJ, hf, hi,
    FramedTarget.hasEnds_congr_problem hb hB he (D.isDisc.hasEnds (T := F) rfl subset_rfl
      (fun _ _ => rfl) h htop hE), ?_, fun i => ?_, ?_⟩
  · rw [hS.read_eq F' hTJ hu.fibre_ne_zero]
    exact hQ
  · change F'.IsSolution x v r (F'.symmetries x v 3 i)
    rw [hsym]
    exact FramedTarget.isSolution_congr_problem hb hB he (D.isSolution_symmetryFields h.notMem i)
  · change F'.HasSign x v r (F'.symmetries x v 3) top E σ
    rw [hsym]
    exact FramedTarget.hasSign_congr_problem hb hB he D.puncture_strictMono.injective hσ

end Cobordism

end KnotContact

end
