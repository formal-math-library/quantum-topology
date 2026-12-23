/-
Parts of a four-manifold over a triangle which are discs.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreSurface
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue
import Canon.Lemmas.Triangulation.SimplexRange

/-!
# Parts of a four-manifold over a triangle which are discs

Let a four-manifold over the triangulated four-manifold `N` be standard over the edges and regular
over the triangles.  If its part over each triangle is connected of Euler characteristic one, it is
a disc, and the manifold can be made standard over all triangles.

## Main definitions

* `HandleCalculus.Gompf.IsDiscOver`: the part over a triangle is a disc.

## Main results

* `HandleCalculus.Gompf.IsStandardOver.nonempty_homeomorph`: the part over a set over which the map
  is standard.
* `HandleCalculus.Gompf.IsRegularOver.of_comp`: regularity along a local diffeomorphism.
* `HandleCalculus.Gompf.IsDiscOver.exists_isDiscFibre`: the disc in a tube about the triangle.
* `HandleCalculus.Gompf.exists_isMoveOver_of_isDiscOver`: the manifold is made standard.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **The Euler characteristics of preimages.**  Let a set be covered by two open ones, and let a
map be a homeomorphism over each subset of the second part.  Then its preimages of the first part
and of the whole set differ as these sets do. -/
theorem eulerCharacteristic_preimage_inter {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {D U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hD : D ⊆ U ∪ V) (e : ∀ Q ⊆ D ∩ V, Nonempty (↥(f ⁻¹' Q) ≃ₜ ↥Q))
    (fS : ∃ N, IsHomologyFinite ↥(f ⁻¹' D) N) (fD : ∃ N, IsHomologyFinite ↥D N)
    (fI : ∃ N, IsHomologyFinite ↥(D ∩ U ∩ V) N) :
    eulerCharacteristic ↥(f ⁻¹' (D ∩ U)) + eulerCharacteristic ↥D =
      eulerCharacteristic ↥(f ⁻¹' D) + eulerCharacteristic ↥(D ∩ U) := by
  obtain ⟨a, ha⟩ := fS
  obtain ⟨b, hb⟩ := fD
  obtain ⟨c, hc⟩ := fI
  obtain ⟨e1⟩ := e (D ∩ V) subset_rfl
  obtain ⟨e2⟩ := e (D ∩ U ∩ V) fun x hx => ⟨hx.1.1, hx.2⟩
  have hI : ∀ {N : ℕ} {Z : Type} [TopologicalSpace Z] {S U V : Set Z},
      IsHomologyFinite ↥(S ∩ U ∩ V) N → IsHomologyFinite ↥(S ∩ V ∩ U) N := fun h => by
    rwa [inter_right_comm]
  have hS : f ⁻¹' D ⊆ f ⁻¹' U ∪ f ⁻¹' V := preimage_mono hD
  let N := max a (max b c)
  have ha' := ha.mono (show a ≤ N by omega)
  have hb' := hb.mono (show b ≤ N by omega)
  have hc' := hc.mono (show c ≤ N by omega)
  have hc'' : IsHomologyFinite ↥(f ⁻¹' D ∩ f ⁻¹' U ∩ f ⁻¹' V) N := hc'.of_homeomorph e2.symm
  have h1 := (FurtherNotions.isHomologyFinite_of_isOpen hU hV hD
    (FurtherNotions.isHomologyFinite_inter_left hU hV hD hb' hc')
    (FurtherNotions.isHomologyFinite_inter_left hV hU (union_comm U V ▸ hD) hb' (hI hc')) hc').2
  have h2 := (FurtherNotions.isHomologyFinite_of_isOpen (hU.preimage hf) (hV.preimage hf) hS
    (FurtherNotions.isHomologyFinite_inter_left (hU.preimage hf) (hV.preimage hf) hS ha' hc'')
    (FurtherNotions.isHomologyFinite_inter_left (hV.preimage hf) (hU.preimage hf)
      (union_comm (f ⁻¹' U) _ ▸ hS) ha' (hI hc'')) hc'').2
  rw [← preimage_inter, ← preimage_inter, ← preimage_inter,
    eulerCharacteristic_eq_of_homeomorph e1, eulerCharacteristic_eq_of_homeomorph e2] at h2
  omega

/-- **A part of a connected set is connected** if another part covers the rest, is open, and meets
it in a connected set. -/
theorem isPreconnected_inter {X : Type*} [TopologicalSpace X] {S U V : Set X}
    (hS : IsPreconnected S) (hU : IsOpen U) (hV : IsOpen V) (h : S ⊆ U ∪ V)
    (hI : IsPreconnected (S ∩ U ∩ V)) : IsPreconnected (S ∩ U) := by
  classical
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ S ∩ U ∩ V, f z = c := by
    rcases (S ∩ U ∩ V).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · exact ⟨true, fun z hz => absurd hz (h0 ▸ notMem_empty z)⟩
    · exact ⟨f z, fun y hy => hI.constant (hf.mono inter_subset_left) hy hz⟩
  let g : X → Bool := fun z => if z ∈ U then f z else c
  have hgf : ∀ z ∈ U, g z = f z := fun z hz => if_pos hz
  have hgc : ∀ z ∈ S ∩ V, g z = c := fun z hz => by
    by_cases hzU : z ∈ U
    · exact (hgf z hzU).trans (hc z ⟨⟨hz.1, hzU⟩, hz.2⟩)
    · exact if_neg hzU
  have hg : ContinuousOn g S := fun z hz => by
    rcases h hz with hzU | hzV
    · have h1 : ContinuousWithinAt g (S ∩ U) z :=
        (hf z ⟨hz, hzU⟩).congr (fun w hw => hgf w hw.2) (hgf z hzU)
      exact (continuousWithinAt_inter (hU.mem_nhds hzU)).1 h1
    · have h1 : ContinuousWithinAt g (S ∩ V) z :=
        continuousWithinAt_const.congr hgc (hgc z ⟨hz, hzV⟩)
      exact (continuousWithinAt_inter (hV.mem_nhds hzV)).1 h1
  rw [← hgf x hx.2, ← hgf y hy.2]
  exact hS.constant hg hx.1 hy.1

variable {M N : ClosedFour}

/-- The part over a set over which a map is standard is homeomorphic to the set. -/
theorem IsStandardOver.nonempty_homeomorph {f : C(M.carrier, N.carrier)} {Q : Set N.carrier}
    (h : IsStandardOver f Q) : Nonempty (↥(f ⁻¹' Q) ≃ₜ ↥Q) :=
  ⟨(Equiv.ofBijective (Q.restrictPreimage f) ⟨fun x y hxy => Subtype.ext
    (h.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun q => by
      obtain ⟨y, hy⟩ := h.subset_range q.2
      exact ⟨⟨y, show f y ∈ Q from hy.symm ▸ q.2⟩, Subtype.ext hy⟩⟩).toHomeomorphOfContinuousClosed
    (f.continuous.restrictPreimage) (f.continuous.isClosedMap.restrictPreimage Q)⟩

/-- The plane outside the unit disc is connected, and its homology is of finite type. -/
theorem isPreconnected_exterior : IsPreconnected {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} ∧
    ∃ N, IsHomologyFinite {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} N := by
  let L := Complex.orthonormalBasisOneI.repr
  have h1 : L '' {z | 1 < ‖z‖} = {x | 1 < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [mem_ofPred_eq, L.norm_map]
    · exact fun hx => ⟨L.symm x, by rwa [mem_ofPred_eq, L.symm.norm_map], L.apply_symm_apply x⟩
  rw [← h1]
  refine ⟨IsPreconnected.image ?_ L L.continuous.continuousOn, 3, ?_⟩
  · convert Jordan.isPreconnected_compl_closedBall 0 1 using 1
    ext z
    simp
  · exact (FloerAnalysis.MorseCount.euler_annulus isOpen_Ioi ordConnected_Ioi
      (Ioi_subset_Ioi zero_le_one) (mem_Ioi.2 one_lt_two)).1.of_homeomorph
        (L.toHomeomorph.isEmbedding.homeomorphImage _)

/-- A simplex is contractible. -/
private theorem contractibleSpace_of_simplex {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {k : ℕ} (s : T.Simplex k) : ContractibleSpace ↥(T.simplex s.1) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact (s.isEmbedding_toSingular.toHomeomorph.trans
    (.setCongr s.range_toSingular_eq_simplex)).symm.contractibleSpace

/-- The part over the disc `D` of a four-manifold with a map to `N` is a disc: the map is standard
or regular at the points over `D`, and these form a connected space with the homology of a disc in
the sense of the Euler characteristic. -/
structure IsDiscOver (f : M.carrier → N.carrier) (D : Set N.carrier) : Prop where
  isRegularOver : ∀ y, f y ∈ D → IsStandardAt f (f y) ∨ IsRegularOver f D y
  isConnected : IsConnected (f ⁻¹' D)
  exists_isHomologyFinite : ∃ N, IsHomologyFinite ↥(f ⁻¹' D) N
  eulerCharacteristic_eq : eulerCharacteristic ↥(f ⁻¹' D) = 1

/-- If a map is standard over a triangle, the part over the triangle is a disc. -/
theorem IsStandardOver.isDiscOver {T : TriangulationB N.carrier} {s : T.Simplex 2}
    {f : C(M.carrier, N.carrier)} (h : IsStandardOver f (T.simplex s.1)) :
    IsDiscOver f (T.simplex s.1) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have := contractibleSpace_of_simplex s
  have := e.contractibleSpace
  exact ⟨fun y hy => .inl (h _ hy), isConnected_iff_connectedSpace.2 inferInstance,
    ⟨1, isHomologyFinite_of_contractibleSpace⟩,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _⟩

/-- Regularity passes along a local diffeomorphism to another manifold. -/
theorem IsRegularOver.of_comp {M' : ClosedFour} {f : M.carrier → N.carrier}
    {f' : M'.carrier → N.carrier} {D : Set N.carrier} {y : M.carrier} (h : IsRegularOver f D y)
    {θ : M.carrier → M'.carrier} (hθ : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ θ y)
    (he : f' ∘ θ =ᶠ[𝓝 y] f) : IsRegularOver f' D (θ y) := by
  obtain ⟨ψ, hψ, hD, ⟨p, hp⟩, hf, hs⟩ := h
  have h0 : f' (θ y) = f y := he.eq_of_nhds
  have hf' : ∀ᶠ z in 𝓝 (θ y), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f' z := by
    obtain ⟨Φ, hΦ, hθΦ⟩ := id hθ
    rw [← hθ.map_nhds_eq', eventually_map]
    filter_upwards [hf, he.eventually_nhds, Φ.open_source.mem_nhds hΦ] with z hz hez hzΦ
    exact Manifold.contMDiffAt_of_eventually_comp_eq ⟨Φ, hzΦ, hθΦ⟩ hz hez
  refine ⟨ψ, hψ, hD, ⟨p, hp.trans h0.symm⟩, hf', ?_⟩
  have h1 : MDifferentiableAt (𝓡∂ 4) (𝓡 2) (fun z => (invFun ψ (f' z)).2) (θ y) := by
    have h2 := (hψ.isLocalDiffeomorphAt_invFun p).contMDiffAt
    rw [hp, ← h0] at h2
    exact (contMDiffAt_snd.comp _ (h2.comp _ hf'.self_of_nhds)).mdifferentiableAt (by simp)
  have h3 : (fun z => (invFun ψ (f' z)).2) ∘ θ =ᶠ[𝓝 y] fun z => (invFun ψ (f z)).2 :=
    he.fun_comp fun q => (invFun ψ q).2
  rw [← h3.mfderiv_eq, mfderiv_comp y h1 (hθ.mdifferentiableAt (by simp))] at hs
  exact Surjective.of_comp hs

/-- **What lies over a disc is a disc still** if the manifold does not change near this part. -/
theorem IsDiscOver.of_agreeOver {A B : FourOver N.carrier} {D U : Set N.carrier} (hD : IsClosed D)
    (hU : IsOpen U) (hDU : D ⊆ U) (h : AgreeOver A B U) (hA : IsDiscOver A.map D) :
    IsDiscOver B.map D := by
  obtain ⟨θ, hθ, hl⟩ := id h
  have hb : BijOn θ (A.map ⁻¹' D) (B.map ⁻¹' D) := by
    refine ⟨fun x hx => ?_, hθ.injOn.mono (preimage_mono hDU), fun y hy => ?_⟩
    · rw [mem_preimage, (hl x (hDU hx)).2.2]
      exact hx
    · obtain ⟨x, hx, rfl⟩ := hθ.surjOn (hDU hy)
      exact ⟨x, by rwa [mem_preimage, (hl x hx).2.2] at hy, rfl⟩
  have hc : ContinuousOn θ (A.map ⁻¹' D) := fun x hx =>
    (hl x (hDU hx)).1.contMDiffAt.continuousAt.continuousWithinAt
  have : CompactSpace ↥(A.map ⁻¹' D) :=
    isCompact_iff_compactSpace.1 (hD.preimage A.map.continuous).isCompact
  let e : ↥(A.map ⁻¹' D) ≃ₜ ↥(B.map ⁻¹' D) :=
    Continuous.homeoOfEquivCompactToT2 (f := hb.equiv θ) (hc.mapsToRestrict hb.mapsTo)
  refine ⟨fun y hy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    refine (hA.isRegularOver x hx).imp (fun h1 => ?_) fun h1 => h1.of_comp (hl x (hDU hx)).1
      (eventually_of_mem ((hU.preimage A.map.continuous).mem_nhds (hDU hx)) fun z hz =>
        (hl z hz).2.2)
    rw [(hl x (hDU hx)).2.2]
    exact h.isStandardAt hU (hDU hx) h1
  · have := isConnected_iff_connectedSpace.1 hA.isConnected
    exact isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous)
  · obtain ⟨n, hn⟩ := hA.exists_isHomologyFinite
    exact ⟨n, hn.of_homeomorph e⟩
  · rw [← eulerCharacteristic_eq_of_homeomorph e, hA.eulerCharacteristic_eq]

/-- **A triangle over which there is a disc**: the fibre in a tube. -/
theorem IsDiscOver.exists_isDiscFibre {T : TriangulationB N.carrier} {s : T.Simplex 2}
    {φ : CellModel 2 2 → N.carrier} (hφ : IsSimplexTube s φ) {f : C(M.carrier, N.carrier)}
    (h : IsDiscOver f (T.simplex s.1))
    (hs : IsStandardOver f (T.simplex s.1 \ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0})) :
    ∃ σ, IsDiscFibre f φ σ := by
  have hj : IsEmbedding fun x : EuclideanSpace ℝ (Fin 2) => φ (x, 0) :=
    (hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      hφ.injective).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  set D := T.simplex s.1
  set V : Set N.carrier := (φ '' (closedBall 0 1 ×ˢ {0}))ᶜ
  have hV : IsOpen V := (((isCompact_closedBall _ _).prod isCompact_singleton).image
    hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl
  have hDU : D ∩ range φ = φ '' {p | p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨hy, p, rfl⟩
      exact ⟨p, (hφ.mem_simplex_iff p).1 hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hφ.mem_simplex_iff p).2 hp, mem_range_self p⟩
  have hDV : D ⊆ range φ ∪ V := fun y _ => by
    by_cases hy : y ∈ V
    · exact .inr hy
    · obtain ⟨p, -, rfl⟩ := not_not.1 hy
      exact .inl (mem_range_self p)
  have hI : D ∩ range φ ∩ V = (fun x => φ (x, 0)) '' {x | 1 < ‖x‖} := by
    rw [hDU]
    ext y
    constructor
    · rintro ⟨⟨⟨x, v⟩, rfl : v = 0, rfl⟩, hy⟩
      exact ⟨x, not_le.1 fun hx => hy ⟨(x, 0), ⟨mem_closedBall_zero_iff.2 hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨(x, 0), rfl, rfl⟩, fun ⟨p, ⟨hp, _⟩, he⟩ => ?_⟩
      rw [hφ.injective he] at hp
      exact hx.not_ge (mem_closedBall_zero_iff.1 hp)
  have hsV : IsStandardOver f (D ∩ V) := hs.mono fun y hy => ⟨hy.1, fun ⟨p, hp, hpy⟩ =>
    hy.2 ⟨p, ⟨mem_closedBall_zero_iff.2 hp.1.le, hp.2⟩, hpy⟩⟩
  obtain ⟨hc, n, hn⟩ := isPreconnected_exterior
  have := contractibleSpace_of_simplex s
  refine IsRegularFibre.exists_isDiscFibre ?_ hφ.toIsCellTube (hφ.isStandardOver_end hs) ?_ ?_
  · rintro y ⟨p, hp, hpy⟩
    have hy : f y ∈ D := hpy ▸ (hφ.mem_simplex_iff p).2 hp
    rcases h.isRegularOver y hy with h1 | h1
    · have h2 : IsStandardOver f {f y} := fun q hq => hq ▸ h1
      exact ⟨h2.eventually_contMDiffAt rfl,
        hφ.surjective_mfderiv (h2.isLocalDiffeomorphAt rfl) ⟨p, hpy⟩⟩
    · refine ⟨?_, h1.surjective_mfderiv hy hφ.toIsCellTube hφ.mem_simplex_iff ⟨p, hpy⟩⟩
      obtain ⟨_, _, _, _, h2, _⟩ := h1
      exact h2
  · rw [← hDU]
    obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_two
    have hxI : φ (x, 0) ∈ D ∩ range φ ∩ V :=
      hI.superset ⟨x, by rw [mem_ofPred_eq, hx]; exact one_lt_two, rfl⟩
    obtain ⟨y, hy⟩ := hsV.subset_range ⟨hxI.1.1, hxI.2⟩
    refine ⟨⟨y, (congrArg (· ∈ D ∩ range φ) hy).mpr hxI.1⟩, isPreconnected_inter
      h.isConnected.isPreconnected (hφ.isOpen_range.preimage f.continuous)
      (hV.preimage f.continuous) (preimage_mono hDV) ?_⟩
    obtain ⟨e⟩ := (hsV.mono fun z hz => ⟨hz.1.1, hz.2⟩ :
      IsStandardOver f (D ∩ range φ ∩ V)).nonempty_homeomorph
    have := isConnected_iff_connectedSpace.1
      ⟨⟨_, hxI⟩, hI ▸ hc.image _ hj.continuous.continuousOn⟩
    exact (isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)).isPreconnected
  · rw [← hDU]
    have h1 := eulerCharacteristic_preimage_inter f.continuous hφ.isOpen_range hV hDV
      (fun Q hQ => (hsV.mono hQ).nonempty_homeomorph) h.exists_isHomologyFinite
      ⟨1, isHomologyFinite_of_contractibleSpace⟩ (hI ▸ ⟨n, hn.of_homeomorph (hj.homeomorphImage _)⟩)
    have h2 : D ∩ range φ = range fun x : EuclideanSpace ℝ (Fin 2) => φ (x, 0) := by
      rw [hDU]
      ext y
      exact ⟨fun ⟨⟨x, v⟩, hv, hy⟩ => ⟨x, by rw [← hy, show v = 0 from hv]⟩,
        fun ⟨x, hx⟩ => ⟨(x, 0), rfl, hx⟩⟩
    have h3 : eulerCharacteristic ↥(D ∩ range φ) = 1 := by
      rw [h2, ← eulerCharacteristic_eq_of_homeomorph hj.toHomeomorph]
      exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
    rw [h.eulerCharacteristic_eq, h3,
      BordismB.eulerCharacteristic_eq_one_of_contractibleSpace ↥D] at h1
    omega

/-- **From discs over the triangles to a map that is standard over them.** -/
theorem exists_isMoveOver_of_isDiscOver {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {A : FourOver N.carrier} (hA : IsAdmissible A) (hs : IsStandardOver A.map (skeleton T 2))
    (h : ∀ t : T.Simplex 2, IsDiscOver A.map (T.simplex t.1)) :
    ∃ B, IsMoveOver (skeleton T 2)ᶜ A B ∧ IsStandardOver B.map (skeleton T 3) := by
  obtain ⟨B, h1, -, h2⟩ := exists_isMoveOver_simplices (k := 2) (l := 2)
    (P := fun A => ∀ t : T.Simplex 2, IsDiscOver A.map (T.simplex t.1)) hT rfl
    (fun s φ hφ A _ hPA _ hφs => by
      obtain ⟨σ, hσ⟩ := (hPA s).exists_isDiscFibre hφ hφs
      obtain ⟨B, K, hK, hKφ, hAB, hB⟩ := hσ.exists_isMoveOver hφ.toIsCellTube two_pos
        (hφ.isStandardOver_end hφs)
      refine ⟨B, K, hK, hKφ, hAB, fun t => ?_, hB⟩
      by_cases hst : s = t
      · subst hst
        refine IsStandardOver.isDiscOver fun q hq => ?_
        by_cases hqφ : q ∈ range φ
        · obtain ⟨p, rfl⟩ := hqφ
          exact hB _ ⟨p, (hφ.mem_simplex_iff p).1 hq, rfl⟩
        · exact hAB.agreeOver.isStandardAt hK.isClosed.isOpen_compl (fun h => hqφ (hKφ h))
            (hφs q ⟨hq, fun ⟨p, _, hp⟩ => hqφ ⟨p, hp⟩⟩)
      · refine (hPA t).of_agreeOver (isClosed_simplex t.1) hK.isClosed.isOpen_compl
          (fun q hq hqK => ?_) hAB.agreeOver
        obtain ⟨p, rfl⟩ := hKφ hqK
        exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le ((hφ.subset_carrier p).trans
          (EulerVect.mem_simplex_iff_carrier_subset.1 hq)) (by rw [s.2.2, t.2.2])))) hA h hs
  exact ⟨B, h1, h2⟩

end HandleCalculus.Gompf
