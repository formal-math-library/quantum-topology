/-
Limits of framed local systems of glued flags.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeCrossing
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Framed local systems as limits

A framed local system is given by the flags at the centres of the triangles and the crossings of
the chosen sides.  When other flags and crossings converge to these, the systems that they give
converge to it.

## Main statements

* `FockGoncharov.tendsto_units_of_tendsto_val`, `FockGoncharov.continuous_quotient_smul`.
* `FockGoncharov.isLimit_gluedSystem`: the limit.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {m : ℕ}

/-- Invertible matrices converge when their entries do. -/
theorem tendsto_units_of_tendsto_val {α : Type*} {l : Filter α} {a : α → GL (Fin m) ℂ}
    {b : GL (Fin m) ℂ}
    (h : Tendsto (fun n => (a n : Matrix (Fin m) (Fin m) ℂ)) l (𝓝 (b : Matrix (Fin m) (Fin m) ℂ))) :
    Tendsto a l (𝓝 b) := by
  refine Units.isInducing_embedProduct.tendsto_nhds_iff.2 ?_
  have hb := ((Matrix.isUnit_iff_isUnit_det (b : Matrix (Fin m) (Fin m) ℂ)).1 b.isUnit).ne_zero
  have hinv : Tendsto (fun n => ((a n : Matrix (Fin m) (Fin m) ℂ))⁻¹) l
      (𝓝 ((b : Matrix (Fin m) (Fin m) ℂ))⁻¹) :=
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ hb)).tendsto.comp h
  simp only [← Matrix.coe_units_inv] at hinv
  exact h.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp hinv)

/-- The classes of invertible matrices act continuously on the flags. -/
theorem continuous_quotient_smul :
    Continuous fun p : (GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)) × Flag ℂ m =>
      @HSMul.hSMul PGL(m, ℂ) (Flag ℂ m) (Flag ℂ m) _ p.1 p.2 := by
  rw [← ((QuotientGroup.isOpenQuotientMap_mk).prodMap
    (QuotientGroup.isOpenQuotientMap_mk)).continuous_comp_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_snd)

variable {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- Systems whose transports and whose framings, on one neighbourhood of each puncture, converge
themselves have the limit as a limit in the moduli space. -/
theorem FramedLocalSystem.isLimit_of_tendsto {Lseq : ℕ → FramedLocalSystem ℂ m P}
    {L : FramedLocalSystem ℂ m P}
    (hT : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), Tendsto
      (fun k => (transport (Lseq k).localSystem γ : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)))
      atTop (𝓝 (transport L.localSystem γ)))
    (hF : ∀ p : P, ∃ U ∈ 𝓝 (p : M),
      (∀ (k : ℕ) (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        (Lseq k).flag p y = transport (Lseq k).localSystem γ • (Lseq k).flag p x) ∧
      ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ U →
        Tendsto (fun k => (Lseq k).flag p z) atTop (𝓝 (L.flag p z))) :
    FramedLocalSystem.IsLimit Lseq L :=
  ⟨Lseq, fun _ => ⟨1, fun _ _ _ => by simp, fun _ => Eventually.of_forall fun _ => by simp⟩,
    hT, hF⟩

variable [CompactSpace M] [T2Space M]
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

/-- An element of `PGL_m(ℂ)` in the quotient group with its topology. -/
def quotClass (a : PGL(m, ℂ)) : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ) := a

omit [CompactSpace M] [T2Space M] in
/-- The transports to the centres are a gauge for the crossings of the chosen sides. -/
theorem isGauge_classTransport {K : Type*} [Field K] {L : FramedLocalSystem K m P}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {J : E → PGL(m, K)}
    (hJ : ∀ e q', T.IsMate (σ e) q' → J e = centreCrossing T L (σ e) q') :
    T.IsGauge (T.edgeCrossing σ J)
      fun f x => classTransport L.localSystem (T.faceClass f x triangleCentre) := by
  intro f g k l x y hq hx hy hxy
  have e := centreCrossing_eq (L := L) hq hx hy hxy
  rw [classTransport_faceClass_symm f triangleCentre x, mul_inv_eq_iff_eq_mul] at e
  beta_reduce
  rw [e]
  congr 1
  rcases IdealTriangulation.eq_or_eq_of_isMate hσ hq with h | h
  · rw [IdealTriangulation.edgeCrossing_of_eq h, hJ _ (g, l) (h ▸ hq), ← h]
  · have hne : (f, k) ≠ σ (T.side f k) := fun h' => hq.1 (by
      rw [h', show T.side f k = T.side g l from hq.2]
      exact h.symm)
    rw [IdealTriangulation.edgeCrossing_of_ne hne, show T.side f k = T.side g l from hq.2,
      hJ _ (f, k) (h ▸ hq.symm), ← h, centreCrossing_inv (g, l) (f, k)]

/-- **Systems of glued flags converge with their flags and crossings.** -/
theorem isLimit_gluedSystem (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {L : FramedLocalSystem ℂ m P} {G₀ : F → Fin 3 → Flag ℂ m}
    (hG₀ : ∀ f i, IsCornerFlag T L f i triangleCentre (G₀ f i)) {J₀ : E → PGL(m, ℂ)}
    (hJ₀ : ∀ e q', T.IsMate (σ e) q' → J₀ e = centreCrossing T L (σ e) q')
    {J : ℕ → E → PGL(m, ℂ)} {G : ℕ → F → Fin 3 → Flag ℂ m}
    (hJ : ∀ e, Tendsto (fun n => quotClass (J n e)) atTop (𝓝 (quotClass (J₀ e))))
    (hG : ∀ f i, Tendsto (fun n => G n f i) atTop (𝓝 (G₀ f i)))
    (hglue : ∀ n, IsGluedFlags T (T.edgeCrossing σ (J n)) (G n)) :
    FramedLocalSystem.IsLimit
      (fun n => gluedSystem (η := T.edgeGauge σ (J n) J₀
          fun f x => classTransport L.localSystem (T.faceClass f x triangleCentre))
        (IdealTriangulation.isGauge_edgeGauge hσ (isGauge_classTransport hσ hJ₀))
        (hglue n) hσ) L := by
  let q : PGL(m, ℂ) → GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ) := quotClass
  have hq : ∀ a b : PGL(m, ℂ), q (a * b) = q a * q b := fun _ _ => rfl
  have hqi : ∀ a : PGL(m, ℂ), q a⁻¹ = (q a)⁻¹ := fun _ => rfl
  let η₀ : F → idealTriangle → PGL(m, ℂ) := fun f x =>
    classTransport L.localSystem (T.faceClass f x triangleCentre)
  let η : ℕ → F → idealTriangle → PGL(m, ℂ) := fun n => T.edgeGauge σ (J n) J₀ η₀
  have hη : ∀ f x, Tendsto (fun n => q (η n f x)) atTop (𝓝 (q (η₀ f x))) := by
    intro f x
    by_cases h : ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (f, k) ≠ σ (T.side f k)
    · obtain ⟨k, hk, hne⟩ := h
      simp only [η, IdealTriangulation.edgeGauge_of_ne hk hne, hq, hqi]
      have h1 := ((hJ (T.side f k)).mul_const (q (J₀ (T.side f k)))⁻¹).mul_const (q (η₀ f x))
      rw [show quotClass (J₀ (T.side f k)) * (q (J₀ (T.side f k)))⁻¹ * q (η₀ f x) = q (η₀ f x) by
        simp [q]] at h1
      exact h1
    · have e : ∀ n, η n f x = η₀ f x := fun n => dif_neg h
      simp only [e]
      exact tendsto_const_nhds
  have hface : ∀ f x y, Tendsto (fun n => q ((η n f y)⁻¹ * η n f x)) atTop
      (𝓝 (q (classTransport L.localSystem (T.faceClass f x y)))) := by
    intro f x y
    have e : classTransport L.localSystem (T.faceClass f x y) = (η₀ f y)⁻¹ * η₀ f x := by
      simp only [η₀]
      rw [classTransport_faceClass_symm f y triangleCentre, inv_inv, ← classTransport_trans,
        T.faceClass_trans]
    simp only [e, hq, hqi]
    exact (hη f y).inv.mul (hη f x)
  refine FramedLocalSystem.isLimit_of_tendsto (fun a b γ => ?_) fun p => ?_
  · obtain ⟨l, hl⟩ := T.exists_classTransport_eq_prod (Path.Homotopic.Quotient.mk γ)
    have key : ∀ l : List (F × idealTriangle × idealTriangle), Tendsto
        (fun n => q ((l.map fun s => (η n s.1 s.2.2)⁻¹ * η n s.1 s.2.1).prod)) atTop
        (𝓝 (q ((l.map fun s =>
          classTransport L.localSystem (T.faceClass s.1 s.2.1 s.2.2)).prod))) := fun l => by
      induction l with
      | nil => exact tendsto_const_nhds
      | cons s l ih =>
        simp only [List.map_cons, List.prod_cons, hq]
        exact (hface s.1 s.2.1 s.2.2).mul ih
    have e : ∀ n, classTransport (gluedSystem (η := η n)
        (IdealTriangulation.isGauge_edgeGauge hσ (isGauge_classTransport hσ hJ₀))
        (hglue n) hσ).localSystem (Path.Homotopic.Quotient.mk γ) =
          (l.map fun s => (η n s.1 s.2.2)⁻¹ * η n s.1 s.2.1).prod := fun n => by
      rw [hl PGL(m, ℂ)]
      exact congrArg List.prod (List.map_congr_left fun s _ => classTransport_gluedSystem
        (η := η n) _ _ hσ s.1 s.2.1 s.2.2)
    have h1 := key l
    rw [← hl _ L.localSystem] at h1
    simp only [← e] at h1
    exact h1
  · choose r hr hrflag using fun f i => isCornerFlag_iff.1 (hG₀ f i)
    obtain ⟨V, hV, hVU⟩ := exists_nhds_subset_cornerRegion (T := T) p
    obtain ⟨W, hW, hWc⟩ := mem_comap.1 (eventually_exists_corner T p (s := fun f i =>
      {x | 1 / 2 < (x : Fin 3 → ℝ) i ∧ _}) fun f i => inter_mem
        (preimage_mem_comap ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds
          (by norm_num))) (hrflag f i))
    refine ⟨V ∩ W, inter_mem hV hW, fun n _ _ γ hγ => vertexFlag_flat (η := η n)
      (IdealTriangulation.isGauge_edgeGauge hσ (isGauge_classTransport hσ hJ₀)) (hglue n) hσ γ
      fun t => hVU _ (hγ t).1, fun z hz => ?_⟩
    obtain ⟨f, i, x, ⟨hx, hflag⟩, rfl, hp⟩ := hWc hz.2
    have := neBot_corner i
    rw [show r f i = p from Subtype.ext (tendsto_nhds_unique (hr f i) hp)] at hflag
    have e : L.flag p (T.faceMap f x) = (η₀ f x)⁻¹ • G₀ f i := by
      simp only [η₀]
      rw [Set.mem_ofPred_eq] at hflag
      rw [hflag, inv_smul_smul]
    show Tendsto (fun n => vertexFlag T (η n) (G n) (T.faceMap f x)) atTop _
    have hv : ∀ n, vertexFlag T (η n) (G n) (T.faceMap f x) = (η n f x)⁻¹ • G n f i := fun n =>
      vertexFlag_apply (η := η n)
        (IdealTriangulation.isGauge_edgeGauge hσ (isGauge_classTransport hσ hJ₀)) (hglue n) hx
    simp only [e, hv]
    have h1 := ((continuous_quotient_smul (m := m)).tendsto ((q (η₀ f x))⁻¹, G₀ f i)).comp
      (((hη f x).inv).prodMk_nhds (hG f i))
    exact h1

end FockGoncharov
