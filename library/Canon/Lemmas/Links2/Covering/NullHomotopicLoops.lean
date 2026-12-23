/-
Coverings whose loops run over null-homotopic loops.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Coverings without loops

If every loop of a covering space runs over a null-homotopic loop of the base, then each component
of the covering space is a universal cover of the base.

## Main results

* `Published2.Links.Covering.exists_homeomorph_pathComponent`
-/

open Set Topology unitInterval

namespace Published2.Links.Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Paths with the same ends are homotopic when the first followed by the reversed second is
null-homotopic. -/
theorem homotopic_of_trans_symm {x y : X} {γ δ : Path x y}
    (h : (γ.trans δ.symm).Homotopic (Path.refl x)) : γ.Homotopic δ := by
  refine Path.Homotopic.Quotient.eq.1 ((Path.Homotopic.Quotient.trans_right_cancel_iff
    (Path.Homotopic.Quotient.mk δ).symm).1 ?_)
  rw [Path.Homotopic.Quotient.trans_symm]
  exact Path.Homotopic.Quotient.eq.2 h

variable (cov : IsCoveringMap p)

include cov in
/-- Two paths of the base that lift to paths with the same ends are homotopic when the loops of the
covering space run over null-homotopic loops. -/
theorem homotopic_of_lifts
    (h : ∀ (e : E) (γ : Path e e), (γ.map cov.continuous).Homotopic (Path.refl (p e)))
    {x y : X} {γ δ : Path x y} {e e' : E} (Γ Δ : Path e e') (hΓ : ∀ t, γ t = p (Γ t))
    (hΔ : ∀ t, δ t = p (Δ t)) : γ.Homotopic δ := by
  refine .of_forall_eq hΓ hΔ (homotopic_of_trans_symm (γ := Γ.map cov.continuous)
    (δ := Δ.map cov.continuous) (.of_forall_eq (fun t => ?_) (fun _ => rfl) (h e (Γ.trans Δ.symm))))
  rw [Path.map_trans, Path.map_symm]

/-- **The components of a covering without loops**: if every loop of a covering space of a locally
path connected space runs over a null-homotopic loop, then the component of a point `e₀` is the
universal cover of the base with the base point below `e₀`. -/
theorem exists_homeomorph_pathComponent [LocallyPathConnectedSpace X]
    (h : ∀ (e : E) (γ : Path e e), (γ.map cov.continuous).Homotopic (Path.refl (p e))) (e₀ : E) :
    ∃ φ : UniversalCover X (p e₀) ≃ₜ pathComponent e₀,
      (∀ z, p (φ z) = z.proj) ∧ φ (UniversalCover.basepoint (p e₀)) = e₀ := by
  have := cov.isLocalHomeomorph.locallyPathConnectedSpace
  let f : UniversalCover X (p e₀) → E := fun z => cov.monodromy z.2 ⟨e₀, rfl⟩
  have hpf : ∀ z, p (f z) = z.proj := fun z => (cov.monodromy z.2 _).2
  -- the image of a class is the end of its lift
  have hlift : ∀ z, ∃ (γ : Path (p e₀) z.1) (Γ : Path e₀ (f z)),
      z.2 = Path.Homotopic.Quotient.mk γ ∧ ∀ t, γ t = p (Γ t) := by
    rintro ⟨y, c⟩
    induction c using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨γ, ⟨cov.liftPath γ e₀ γ.source, cov.liftPath_zero .., rfl⟩, rfl, fun t =>
      (congrFun (cov.liftPath_lifts γ e₀ γ.source) t).symm⟩
  have hend : ∀ {e : E} (Γ : Path e₀ e) {y : X} (γ : Path (p e₀) y), (∀ t, γ t = p (Γ t)) →
      f ⟨y, Path.Homotopic.Quotient.mk γ⟩ = e := by
    intro e Γ y γ hγ
    have := (cov.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := e₀) γ.source).2
      ⟨funext fun t => (hγ t).symm, Γ.source⟩
    exact (congrArg (fun δ : C(I, E) => δ 1) this).symm.trans Γ.target
  have hinj : Function.Injective f := by
    intro z z' hz
    obtain ⟨γ, Γ, hc, hγ⟩ := hlift z
    obtain ⟨γ', Γ', hc', hγ'⟩ := hlift z'
    obtain ⟨y, c⟩ := z
    obtain ⟨y', c'⟩ := z'
    obtain rfl : y = y' := (hpf _).symm.trans ((congrArg p hz).trans (hpf _))
    have key := homotopic_of_lifts cov h (Γ.cast rfl hz.symm) Γ' hγ hγ'
    exact congrArg (Sigma.mk y) (hc.trans ((Path.Homotopic.Quotient.eq.2 key).trans hc'.symm))
  -- a class followed by a path goes to the end of the lift of the path
  have hstep : ∀ (z : UniversalCover X (p e₀)) {e : E} (Δ : Path (f z) e) {y : X} (η : Path z.1 y),
      (∀ t, η t = p (Δ t)) → f ⟨y, z.2.trans (Path.Homotopic.Quotient.mk η)⟩ = e := by
    intro z e Δ y η hη
    obtain ⟨γ, Γ, hc, hγ⟩ := hlift z
    rw [hc, ← Path.Homotopic.Quotient.mk_trans]
    refine hend (Γ.trans Δ) _ fun t => ?_
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hγ _, hη _]
  let φ : UniversalCover X (p e₀) ≃ pathComponent e₀ :=
    Equiv.ofBijective (fun z => ⟨f z, (hlift z).elim fun _ h => h.elim fun Γ _ => ⟨Γ⟩⟩)
      ⟨fun _ _ hz => hinj (congrArg Subtype.val hz), fun ⟨e, ⟨Γ⟩⟩ =>
        ⟨⟨p e, Path.Homotopic.Quotient.mk (Γ.map cov.continuous)⟩,
          Subtype.ext (hend Γ _ fun _ => rfl)⟩⟩
  refine ⟨⟨φ, ?_, ?_⟩, hpf, hend (Path.refl e₀) (Path.refl _) fun _ => rfl⟩
  · -- near a point the classes go to a sheet
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun z => ?_)
    intro W hW
    obtain ⟨W', hW'W, hW', hzW'⟩ := mem_nhds_iff.1 hW
    obtain ⟨ψ, hψ, hψp⟩ := cov.isLocalHomeomorph (f z)
    have hp : ∀ {x}, x ∈ ψ.target → p (ψ.symm x) = x := fun hx => by rw [hψp, ψ.right_inv hx]
    have hz : p (f z) = z.1 := hpf z
    have hzt : z.1 ∈ ψ.target := by rw [← hz, hψp]; exact ψ.map_source hψ
    have hzs : ψ.symm z.1 = f z := by rw [← hz, hψp]; exact ψ.left_inv hψ
    have hN : IsOpen (ψ.target ∩ ψ.symm ⁻¹' W') := ψ.isOpen_inter_preimage_symm hW'
    have hzN : z.1 ∈ ψ.target ∩ ψ.symm ⁻¹' W' := ⟨hzt, by rw [mem_preimage, hzs]; exact hzW'⟩
    let lift : ∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ ψ.target) → Path (ψ.symm x) (ψ.symm y) :=
      fun γ hγ =>
        { toFun := fun t => ψ.symm (γ t)
          continuous_toFun := ψ.continuousOn_symm.comp_continuous γ.continuous hγ
          source' := by rw [γ.source]
          target' := by rw [γ.target] }
    have hU : UniversalCover.IsBasicOpen X (pathComponentIn (ψ.target ∩ ψ.symm ⁻¹' W') z.1) :=
      UniversalCover.isBasicOpen_of_isRelSimplyConnected (hN.pathComponentIn z.1)
        (isPathConnected_pathComponentIn hzN) fun x y γ δ hγ hδ => homotopic_of_lifts cov h
          (lift γ fun t => (pathComponentIn_subset (hγ t)).1)
          (lift δ fun t => (pathComponentIn_subset (hδ t)).1)
          (fun t => (hp (pathComponentIn_subset (hγ t)).1).symm)
          (fun t => (hp (pathComponentIn_subset (hδ t)).1).symm)
    have hS : IsOpen (UniversalCover.basicSet (pathComponentIn (ψ.target ∩ ψ.symm ⁻¹' W') z.1)
        z.2) := TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨_, z.1, z.2, hU, mem_pathComponentIn_self hzN, rfl⟩
    refine Filter.mem_map.2 (Filter.mem_of_superset (hS.mem_nhds ⟨Path.refl _, fun _ =>
      mem_pathComponentIn_self hzN, (Path.Homotopic.Quotient.trans_refl _).symm⟩) ?_)
    rintro ⟨y, c⟩ ⟨η, hη, hc⟩
    change Path z.1 y at η
    obtain rfl : c = z.2.trans (Path.Homotopic.Quotient.mk η) := hc
    have hηt : ∀ t, η t ∈ ψ.target := fun t => (pathComponentIn_subset (hη t)).1
    refine hW'W ?_
    have hfy := hstep z ((lift η hηt).cast hzs.symm rfl) η fun t => (hp (hηt t)).symm
    show f _ ∈ W'
    rw [hfy]
    exact η.target ▸ (pathComponentIn_subset (hη 1)).2
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, y, c, hU, hy, rfl⟩
    have hyc : y = p (f ⟨y, c⟩) := (hpf ⟨y, c⟩).symm
    have : φ.symm ⁻¹' UniversalCover.basicSet U c =
        Subtype.val ⁻¹' pathComponentIn (p ⁻¹' U) (f ⟨y, c⟩) := by
      ext k
      constructor
      · rintro ⟨η, hη, hc⟩
        have hη0 : η 0 = p (f ⟨y, c⟩) := η.source.trans hyc
        let Δ : Path (f ⟨y, c⟩) (cov.liftPath η (f ⟨y, c⟩) hη0 1) :=
          ⟨cov.liftPath η (f ⟨y, c⟩) hη0, cov.liftPath_zero .., rfl⟩
        have hΔ : ∀ t, η t = p (Δ t) := fun t => (congrFun (cov.liftPath_lifts η _ hη0) t).symm
        have hk : k.1 = cov.liftPath η (f ⟨y, c⟩) hη0 1 := by
          refine Eq.trans ?_ (hstep ⟨y, c⟩ Δ η hΔ)
          rw [← hc]
          exact (congrArg Subtype.val (φ.apply_symm_apply k)).symm
        exact ⟨Δ.cast rfl hk, fun t => by
          show p (Δ t) ∈ U
          rw [← hΔ]
          exact hη t⟩
      · rintro ⟨Δ, hΔ⟩
        have hk := hstep ⟨y, c⟩ Δ ((Δ.map cov.continuous).cast hyc rfl) fun _ => rfl
        rw [mem_preimage, (φ.symm_apply_eq (y := ⟨p k, _⟩)).2 (Subtype.ext hk.symm)]
        exact ⟨_, hΔ, rfl⟩
    exact this ▸ ((hU.1.preimage cov.continuous).pathComponentIn _).preimage continuous_subtype_val

end Published2.Links.Covering
