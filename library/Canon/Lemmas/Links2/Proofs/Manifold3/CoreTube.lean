/-
The tube about the core of a Dehn filling: the data of the proofs and the official surgery.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Model
import Canon.Lemmas.Links2.Proofs.Manifold3.DehnFillingMaps
import Canon.Lemmas.Links2.Proofs.Manifold3.DehnSurgeryAlong
import Canon.Manifold3.DehnSurgeryAlong

/-!
# The tube about the core of a Dehn filling

`Canon.SpherePair.IsCoreTube T p q k₁ k₂ incl tube` says that the open tube `tube` of `N` has the
exterior `M`, attached so that its meridian is the curve `p μ + q λ` and its longitude the curve
`k₂ μ - k₁ λ` of the torus bounding `M`.

## Main results

* `Published2.Links.CoreTube.exists_isCoreTube_iff`: the spaces with such data are the official Dehn
  fillings of `M` along `p μ + q λ`.
* `Published2.Links.CoreTube.isDehnSurgeryAlong_iff`: the official surgeries along the tube are the
  official Dehn fillings of `M`, the slope being read in the curves of the data.
-/

open Set Metric Topology Manifold3
open scoped Manifold

noncomputable section

namespace Published2.Links.CoreTube

section Homeomorph

variable {ι M M' N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N]

/-- A homeomorphism of the space that is filled carries the Dehn fillings over. -/
theorem isDehnFilling_iff_of_homeomorph (e : M ≃ₜ M') {T : ι → Set M} {T' : ι → Set M'}
    {c : ι → Circle → M} {c' : ι → Circle → M'} (hT : ∀ i, e '' T i = T' i)
    (hc : ∀ i u, e (c i u) = c' i u) :
    Manifold3.IsDehnFilling M T c N ↔ Manifold3.IsDehnFilling M' T' c' N := by
  obtain rfl : (fun i => e '' T i) = T' := funext hT
  obtain rfl : (fun i u => e (c i u)) = c' := funext fun i => funext fun u => hc i u
  refine ⟨IsDehnFilling.of_homeomorph e, fun h => ?_⟩
  simpa only [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] using
    IsDehnFilling.of_homeomorph e.symm h

end Homeomorph

open Canon.SpherePair

variable {M : Type} {N W : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [TopologicalSpace W] {T : BoundaryTori M 1} {p q k₁ k₂ a b : ℤ}
  {incl : M → N} {tube : Circle × ℂ → N}

/-- **Surgery along the core of a filling.**  The results of the official Dehn surgery along the
closed unit tube with the integers `a` and `b` are the official Dehn fillings of `M` along the
curve `a (p μ + q λ) + b (k₂ μ - k₁ λ)`. -/
theorem isDehnSurgeryAlong_iff (h : IsCoreTube T p q k₁ k₂ incl tube)
    (hk : k₁ * p + k₂ * q = 1) :
    Manifold3.IsDehnSurgeryAlong
        (fun x : Circle × closedBall (0 : ℂ) 1 => tube (x.1, (x.2 : ℂ))) a b W ↔
      Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 (a * p + b * k₂) (a * q - b * k₁)) W := by
  set ν : Circle × closedBall (0 : ℂ) 1 → N := fun x => tube (x.1, (x.2 : ℂ)) with hνdef
  have hν : IsEmbedding ν :=
    h.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have himg : ν '' {x | ‖(x.2 : ℂ)‖ < 1} = tube '' {x | ‖x.2‖ < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2), hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩), hx, rfl⟩
  have hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
    rw [himg]
    exact h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  let e : M ≃ₜ ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    h.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (h.range_incl.trans (congrArg compl himg.symm)))
  have he : ∀ x, (e x : N) = incl x := fun _ => rfl
  have hT : e '' range (T.torus 0) = Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := (h.image_unit hk).superset (mem_image_of_mem incl hx)
      exact ⟨(z.1, ⟨z.2, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩), hz, hzx⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, hz, hzx⟩ := (h.image_unit hk).subset ⟨(x.1, (x.2 : ℂ)), hx, rfl⟩
      exact ⟨z, hz, Subtype.ext (hzx.trans hxy)⟩
  have hcurve : ∀ u : Circle, incl (T.curve 0 (a * p + b * k₂) (a * q - b * k₁) u) =
      ν (Manifold3.IsDehnSurgeryAlong.slope a b u) := fun u => by
    refine Eq.trans ?_ (h.tube_torus (u ^ b) (u ^ a)).symm
    simp only [BoundaryTori.curve, ← zpow_mul, ← zpow_add]
    congr 3 <;> ring_nf
  constructor
  · rintro ⟨-, -, -, c, hc, hf⟩
    rw [← DehnSurgery.isDehnFilling_fin_one_iff]
    exact (isDehnFilling_iff_of_homeomorph e (fun _ => hT) fun _ u => Subtype.ext
      ((hcurve u).trans (hc u).symm)).2 hf
  · intro hf
    obtain ⟨j, g, hg⟩ := hf.exists_gluing
    obtain ⟨x, y, hxy⟩ := Manifold3.IsDehnFillingGluing.isCoprime (e := fun _ => T.torus 0)
      (p := fun _ => a * q - b * k₁) (q := fun _ => a * p + b * k₂) hg ()
    refine ⟨hν, hopen, ⟨x * q + y * p, y * k₂ - x * k₁, by linear_combination hxy⟩,
      fun u => e (T.curve 0 (a * p + b * k₂) (a * q - b * k₁) u), hcurve, ?_⟩
    rw [← DehnSurgery.isDehnFilling_fin_one_iff] at hf
    exact (isDehnFilling_iff_of_homeomorph e (fun _ => hT) fun _ _ => rfl).1 hf

/-- **The spaces with a core tube are the Dehn fillings.**  Let `M` be compact, bounded by one
torus, and let `k₁ p + k₂ q = 1`.  A Hausdorff space `N` has an open tube with exterior `M`, whose
meridian is the curve `p μ + q λ` and whose longitude is `k₂ μ - k₁ λ`, exactly if `N` is the
official Dehn filling of `M` along `p μ + q λ`. -/
theorem exists_isCoreTube_iff [T2Space M] [CompactSpace M] [T2Space N]
    (hk : k₁ * p + k₂ * q = 1) :
    (∃ (incl : M → N) (tube : Circle × ℂ → N), IsCoreTube T p q k₁ k₂ incl tube) ↔
      Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 p q) N := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  constructor
  · rintro ⟨incl, tube, h⟩
    simpa only [one_mul] using h.isDehnFilling hk (Or.inl rfl)
  intro hN
  have hM := hN.isTopologicalManifold
  obtain ⟨j, g, hg⟩ := hN.exists_gluing
  have hqp : IsCoprime q p := ⟨k₂, k₁, by linear_combination hk⟩
  have hf := hg.isDehnFillingBy (fun _ => T.isEmbedding 0) (fun _ => rfl)
    (k := fun _ => Canon.torusCurve q p) (fun _ _ => rfl)
    (s := fun _ => Canon.Slope.ofCoprime q p hqp)
    fun _ => Canon.Slope.ofCoprime_isRepresentedBy hqp rfl
  -- the solid torus, glued by the linear map of the data
  obtain ⟨h', hf', hglue⟩ := hf.exists_gluing
    (fun _ => Canon.linearGluing q p k₂ k₁ (by linear_combination hk))
    fun _ => Canon.isRepresentedBy_linearGluing _ hqp
  obtain ⟨k, -, -, -, hG⟩ := (DehnFilling.isDehnFillingBy_iff hM (fun _ => T.isEmbedding 0)
    fun _ => hN.subset_boundary ()).1 hf'
  obtain ⟨col, hcol, hcol0, hcolb⟩ := hM.toOther.exists_boundaryCollar
  obtain ⟨σ, hσ, -, -, hin, -⟩ :=
    hG.exists_openTubes_collar hM hN.subset_boundary hcol hcol0 hcolb
  refine ⟨j, σ (), hG.1, hσ (), ?_, fun z u => ?_⟩
  · rw [hG.range_eq_compl_open hin]
    exact congrArg compl (ciSup_unique (s := fun i => σ i '' {x : Circle × ℂ | ‖x.2‖ < 1}))
  · rw [hin () _ (Circle.norm_coe u).le]
    exact (hglue () (z, u)).symm

end Published2.Links.CoreTube
