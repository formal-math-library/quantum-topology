/-
Loops off finitely many points of a surface that die in the handlebody of a system of circles.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.FundamentalGroup.UnionKernel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds

/-!
# Loops off finitely many points that die

Let a handlebody be given by a system of circles on a closed surface. The loops that miss finitely
many points and die in it are products of loops that run once round the core of a band that misses
the points and whose core bounds: bands about the points, and bands about circles parallel to those
of the system.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsOfSystem.mem_of_bands`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Canon FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- What represents a map of the circle represents the curve that runs round it once. -/
theorem loopRepresents_of_representsLoop {X : Type*} [TopologicalSpace X] {x : X}
    {c : C(Circle, X)} {g : FundamentalGroup X x} (h : RepresentsLoop g c) :
    LoopRepresents (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) g := by
  obtain ⟨q, hq⟩ := h
  have h := (LoopRepresents.of_curveClass c).mulEquivOfPath q.symm
  rwa [show Canon.curveClass c = fromPath (.mk (circleLoop c)) from rfl, ← hq,
    fundamentalGroupMulEquivOfPath_symm_apply] at h

/-- A homomorphism that kills the core of a band kills every closed curve in the band. -/
theorem killsLoop_of_band {M G : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [Group G] {x : M} {φ : FundamentalGroup M x →* G}
    {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    (h : ∀ g : FundamentalGroup M x, LoopRepresents (fun t => b (t, 0)) g → φ g = 1)
    {γ : C(Circle, M)} (hγ : ∀ z, γ z ∈ Set.range b) : KillsLoop φ γ := by
  obtain ⟨B, hB, hBe⟩ := hb.exists_isOpenEmbedding_circle
  have hmem : ∀ z, γ z ∈ Set.range B := fun z => by
    obtain ⟨q, hq⟩ := hγ z
    exact ⟨_, (hBe q.1 q.2).trans hq⟩
  let w : C(Circle, Circle × ℝ) := ⟨fun z => hB.isEmbedding.toHomeomorph.symm ⟨γ z, hmem z⟩,
    hB.isEmbedding.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk hmem)⟩
  have hBw : ∀ z, B (w z) = γ z := fun z =>
    congrArg Subtype.val (hB.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ z, hmem z⟩)
  let κ : C(Circle, M) := ⟨fun z => B (z, 0), hB.continuous.comp (by fun_prop)⟩
  have hκ : KillsLoop φ κ := fun g hg => h g (by
    have := loopRepresents_of_representsLoop hg
    rwa [show (fun t : ℝ => κ (Circle.exp (2 * Real.pi * t))) = fun t => b (t, 0) from
      funext fun t => hBe t 0] at this)
  have hhom : (κ.comp (ContinuousMap.fst.comp w)).Homotopic γ := ⟨{
    toFun := fun z => B ((w z.2).1, (z.1 : ℝ) * (w z.2).2)
    continuous_toFun := hB.continuous.comp (by fun_prop)
    map_zero_left := fun z => by simp [κ]
    map_one_left := fun z => by simp [hBw] }⟩
  exact (hκ.comp_circleMap _).of_homotopic hhom

/-- Freely homotopic curves represent the same loops. -/
theorem loopRepresents_iff_of_homotopy {Y : Type*} [TopologicalSpace Y] {x : Y}
    {g : FundamentalGroup Y x} {H : C(ℝ × ℝ, Y)} (hper : ∀ s t, H (s, t + 1) = H (s, t)) :
    LoopRepresents (fun t => H (0, t)) g ↔ LoopRepresents (fun t => H (1, t)) g := by
  refine ⟨LoopRepresents.of_homotopy hper, fun h => ?_⟩
  have := LoopRepresents.of_homotopy (g := g) (H := H.comp ⟨fun p : ℝ × ℝ => (1 - p.1, p.2),
    by fun_prop⟩) (fun s t => hper _ t)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sub_zero, sub_self] at this
  exact this h

variable {F : BasedSurface} {X : Body F} {n : ℕ} {s : Fin n → SimpleClosedCurve (𝓡 2) F}
  {U : Opens F}

/-- A circle is freely homotopic to the core of a band off a finite set. -/
theorem exists_band_off (hU : (U : Set F)ᶜ.Finite) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ (b : ℝ × ℝ → U) (d : SimpleClosedCurve (𝓡 2) F), IsAnnularBand (𝓡 2) b ∧
      (∀ t, (b (t, 0) : F) = d t) ∧ ∀ {x : F} (g : FundamentalGroup F x),
        LoopRepresents γ.toFun g ↔ LoopRepresents d.toFun g := by
  obtain ⟨b₀, hb₀, hγ, -⟩ := γ.exists_band_subset F.surface.orientation isOpen_univ (subset_univ _)
  obtain ⟨σ, hσ⟩ := (hU.image (bandHeight b₀)).exists_notMem
  have hd : (hb₀.parallel σ).range ⊆ (U : Set F) := by
    rintro _ ⟨t, rfl⟩
    by_contra h
    exact hσ ⟨_, h, hb₀.bandHeight_apply (t, σ)⟩
  obtain ⟨b, hb, hbd, hbU⟩ := (hb₀.parallel σ).exists_band_subset F.surface.orientation U.isOpen hd
  refine ⟨fun q => ⟨b q, hbU ⟨q, rfl⟩⟩, hb₀.parallel σ, hb.codRestrict fun _ => rfl, hbd,
    fun g => ?_⟩
  let H : C(ℝ × ℝ, F) := ⟨fun p => b₀ (p.2, p.1 * σ), hb₀.contMDiff.continuous.comp (by fun_prop)⟩
  have h0 : (fun t => H (0, t)) = γ.toFun := funext fun t => by simpa [H] using hγ t
  have h1 : (fun t => H (1, t)) = (hb₀.parallel σ).toFun := funext fun t => by simp [H]; rfl
  rw [← h0, ← h1]
  exact loopRepresents_iff_of_homotopy fun s t => hb₀.periodic t _

/-- A circle that shrinks to a point bounds in every handlebody. -/
theorem Body.bounds_of_homotopy {d : SimpleClosedCurve (𝓡 2) F} {H : C(ℝ × ℝ, F)} {a : F}
    (hper : ∀ s t, H (s, t + 1) = H (s, t)) (h0 : ∀ t, H (0, t) = a) (h1 : ∀ t, H (1, t) = d t) :
    X.Bounds d := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine Body.bounds_iff.2 ⟨1, X.one_mem, ?_⟩
  rw [← show (fun t => H (1, t)) = d.toFun from funext h1]
  refine (loopRepresents_iff_of_homotopy hper).1 ?_
  rw [show (fun t => H (0, t)) = fun _ => a from funext h0]
  refine ⟨Path.refl a, PathConnectedSpace.somePath _ a, fun _ => rfl, ?_⟩
  refine (congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_)).symm
  exact ((Path.Homotopic.trans_refl _).hcomp (.refl _)).trans
    ⟨(Path.Homotopy.reflTransSymm _).symm⟩

/-- **Loops off finitely many points that die.** A subgroup of the loops off finitely many points
that contains the cores of all bands whose cores bound contains all loops that die. -/
theorem Body.IsOfSystem.mem_of_bands (hX : X.IsOfSystem s) (hU : (U : Set F)ᶜ.Finite) {y : U}
    {H : Subgroup (FundamentalGroup U y)}
    (hH : ∀ (b : ℝ × ℝ → U) (d : SimpleClosedCurve (𝓡 2) F), IsAnnularBand (𝓡 2) b →
      (∀ t, (b (t, 0) : F) = d t) → X.Bounds d →
        ∀ g : FundamentalGroup U y, LoopRepresents (fun t => b (t, 0)) g → g ∈ H)
    (v : Path (y : F) F.point) {g : FundamentalGroup U y}
    (hg : fundamentalGroupMulEquivOfPath v
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, F)) y g) ∈ X) :
    g ∈ H := by
  set i : C(U, F) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hUc : IsPathConnected (U : Set F) := U.isOpen.isConnected_iff_isPathConnected.1
    ⟨⟨_, y.2⟩, by simpa using isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin 2)) hrank hU⟩
  -- the largest normal subgroup
  set N := H.normalCore
  have hN : ∀ (b : ℝ × ℝ → U) (d : SimpleClosedCurve (𝓡 2) F), IsAnnularBand (𝓡 2) b →
      (∀ t, (b (t, 0) : F) = d t) → X.Bounds d →
        ∀ g : FundamentalGroup U y, LoopRepresents (fun t => b (t, 0)) g → g ∈ N :=
    fun b d hb hd hXd g hg c => hH b d hb hd hXd _ (hg.of_isConj (isConj_iff.2 ⟨c, rfl⟩))
  -- loops that die in the closed surface
  have hker : ∀ g, FundamentalGroup.map i y g = 1 → g ∈ N := by
    obtain ⟨W, hW, hWd⟩ := hU.t2_separation
    choose D hD hDe hDW hD0 using fun a : ↥(U : Set F)ᶜ =>
      exists_modelSpace_embedding_subset (E := EuclideanSpace ℝ (Fin 2)) (hW a).2 (hW a).1
    have hDU : ∀ a v, v ≠ 0 → D a v ∈ U := fun a v hv => by
      by_contra h
      have h1 : D a v = a := by
        by_contra hne
        exact (hWd h a.2 hne).le_bot ⟨(hW _).1, hDW a ⟨v, rfl⟩⟩
      exact hv ((hDe a).injective (h1.trans (hD0 a).symm))
    -- bands about the points
    let q : ↥(U : Set F)ᶜ → ℂ → F := fun a z => D a (Complex.orthonormalBasisOneI.repr z)
    let b : ↥(U : Set F)ᶜ → ℝ × ℝ → U := fun a x => ⟨q a (planeBandPoint x), hDU a _ (by
      simpa using planeBandPoint_ne_zero x)⟩
    have hb : ∀ a, IsAnnularBand (𝓡 2) (q a ∘ planeBandPoint) := fun a =>
      isAnnularBand_comp_planeBandPoint (fun z _ =>
        (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
          z).comp (g := D a) (hg := hD a _))
        fun z _ z' _ h => Complex.orthonormalBasisOneI.repr.injective ((hDe a).injective h)
    have hb' : ∀ a, IsAnnularBand (𝓡 2) (b a) := fun a => (hb a).codRestrict fun _ => rfl
    have hbX : ∀ a, X.Bounds ((hb a).parallel 0) := fun a =>
      Body.bounds_of_homotopy (H := ⟨fun p => q a (p.1 * planeBandPoint (p.2, 0)),
        (hDe a).continuous.comp (by unfold planeBandPoint; fun_prop)⟩) (a := a)
        (fun s t => by
          have := planeBandPoint_add_int (t, 0) 1
          simp only [Int.cast_one] at this
          simp [this]) (fun t => by simp [q, hD0]) fun t => congrArg (q a) (by simp)
    intro g hg
    let O : Set F := ⋃ a, Set.range (D a)
    have hO : IsOpen O := isOpen_iUnion fun a => (hDe a).isOpen_range
    have hUO : ∀ x, x ∈ (U : Set F) ∪ O := fun x => by
      by_cases hx : x ∈ U
      · exact .inl hx
      · exact .inr (mem_iUnion.2 ⟨⟨x, hx⟩, 0, hD0 _⟩)
    have key := map_eq_one_of_map_inclusion_union U.isOpen hO hUc (y := y)
      (QuotientGroup.mk' N) (fun γ hγ => ?_) (g := g) ?_
    · exact (QuotientGroup.eq_one_iff _).1 key
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hγ 1)
      have hopen : ∀ a, IsOpen {z | (γ z : F) ∈ Set.range (D a)} := fun a =>
        (hDe a).isOpen_range.preimage (continuous_subtype_val.comp γ.continuous)
      have hall : {z | (γ z : F) ∈ Set.range (D a)} = univ := by
        refine IsClopen.eq_univ ⟨⟨?_⟩, hopen a⟩ ⟨1, ha⟩
        have : {z | (γ z : F) ∈ Set.range (D a)}ᶜ =
            ⋃ c ∈ {c | c ≠ a}, {z | (γ z : F) ∈ Set.range (D c)} := by
          ext z
          simp only [mem_compl_iff, mem_iUnion]
          constructor
          · intro hz
            obtain ⟨c, hc⟩ := mem_iUnion.1 (hγ z)
            exact ⟨c, fun h => hz (h ▸ hc), hc⟩
          · rintro ⟨c, hc, hcz⟩ hz
            exact (hWd c.2 a.2 fun h => hc (Subtype.ext h)).le_bot ⟨hDW c hcz, hDW a hz⟩
        rw [this]
        exact isOpen_biUnion fun c _ => hopen c
      refine killsLoop_of_band (hb' a) (fun g hg => (QuotientGroup.eq_one_iff _).2
        (hN (b a) _ (hb' a) (fun t => rfl) (hbX a) g hg)) fun z => ?_
      obtain ⟨w, hw⟩ := hall.symm ▸ mem_univ z
      have hw0 : Complex.orthonormalBasisOneI.repr.symm w ≠ 0 := fun h => by
        have h0 : w = 0 := by
          rw [← Complex.orthonormalBasisOneI.repr.apply_symm_apply w, h, map_zero]
        exact a.2 (by rw [← hD0 a, ← h0, hw]; exact (γ z).2)
      refine ⟨planeBandCoord (Complex.orthonormalBasisOneI.repr.symm w), Subtype.ext ?_⟩
      show D a (Complex.orthonormalBasisOneI.repr (planeBandPoint _)) = γ z
      rw [planeBandPoint_bandCoord hw0, LinearIsometryEquiv.apply_symm_apply, hw]
    · obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      have h := Path.Homotopic.Quotient.eq.1 hg
      exact Path.Homotopic.Quotient.eq.2
        (h.map (⟨fun y => ⟨y, hUO y⟩, continuous_id.subtype_mk hUO⟩ : C(F, ↥((U : Set F) ∪ O))))
  have hsurj : Surjective (FundamentalGroup.map i y) := fun x => by
    obtain ⟨x, rfl⟩ := (map_homeomorph_bijective (Homeomorph.Set.univ F) ⟨y, trivial⟩).surjective x
    obtain ⟨x, rfl⟩ := surjective_map_inclusion_compl_finite (subset_univ (U : Set F)) isOpen_univ
      (by rwa [← compl_eq_univ_sdiff]) y x
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    exact ⟨fromPath (.mk q), rfl⟩
  -- the loops that come from it are a body in which the system bounds
  let V : Body F := (N.map (FundamentalGroup.map i y)).map
    (fundamentalGroupMulEquivOfPath v).toMonoidHom
  have hV : V.Normal := ((inferInstance : N.Normal).map _ hsurj).map _ (MulEquiv.surjective _)
  have hVs : ∀ j, V.Bounds (s j) := fun j => by
    obtain ⟨b, d, hb, hd, hsd⟩ := exists_band_off hU (s j)
    have := isPathConnected_iff_pathConnectedSpace.1 hUc
    obtain ⟨u⟩ : Joined y (b (0, 0)) := ⟨PathConnectedSpace.somePath (X := ↥(U : Set F)) _ _⟩
    let l := fromPath (.mk ((u.trans hb.coreLoop).trans u.symm))
    have hl : LoopRepresents (fun t => b (t, 0)) l := ⟨hb.coreLoop, u, fun _ => rfl, rfl⟩
    have hXd : X.Bounds d := by
      obtain ⟨g, hg, h⟩ := Body.bounds_iff.1 (hX.2.2.2.2.1 j)
      exact Body.bounds_iff.2 ⟨g, hg, (hsd g).1 h⟩
    refine Body.bounds_iff.2 ⟨_, ⟨_, ⟨l, hN b d hb hd hXd l hl, rfl⟩, rfl⟩, (hsd _).2 ?_⟩
    have h := (hl.mapOfEq i rfl).mulEquivOfPath v
    rwa [show i ∘ (fun t => b (t, 0)) = d.toFun from funext hd, mapOfEq_apply] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, hkg⟩ := hX.2.2.2.2.2 V hV hVs hg
  have h := hker (k⁻¹ * g) (by
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact (fundamentalGroupMulEquivOfPath v).injective hkg)
  exact H.normalCore_le ((Subgroup.mul_mem_cancel_left N (N.inv_mem hk)).1 h)

end FurtherProofs.FloerNaturality

end
