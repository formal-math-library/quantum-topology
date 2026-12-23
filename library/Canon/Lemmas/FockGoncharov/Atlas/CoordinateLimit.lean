/-
The coordinates of framed local systems are a homeomorphism onto their image.
-/
import Canon.Lemmas.FockGoncharov.Atlas.IsomorphicCoordinates
import Canon.Lemmas.FockGoncharov.Atlas.RationalChart
import Canon.Lemmas.FockGoncharov.ModuliLimit
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Limits in the coordinates of an ideal triangulation

Complex framed local systems in general position with respect to an ideal triangulation converge
precisely when their coordinates do.

## Main statements

* `FockGoncharov.FramedLocalSystem.IsLimit.exists_tendsto_coordinates`: a sequence whose limit has
  coordinates has them in the end, and they converge.
* `FockGoncharov.isLimit_of_tendsto_coordinates`: systems converge with their coordinates.
* `FockGoncharov.isLimit_iff_tendsto_coordinates`: the two together.
* `FockGoncharov.FramedLocalSystem.IsLimit.isIsomorphic_of_hasCoordinates`: systems isomorphic to
  one system converge to no other that has coordinates.
-/

open Filter Topology Matrix Surface HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {m : ℕ}

/-! ### Continuity of the functions on flags -/

/-- Minors are continuous functions of the frames. -/
theorem tendsto_wedgeMinor {n : ℕ} {g : ℕ → Fin n → GL (Fin m) ℂ} {g₀ : Fin n → GL (Fin m) ℂ}
    (h : ∀ i, Tendsto (fun k => g k i) atTop (𝓝 (g₀ i))) (a : Fin n → ℕ) :
    Tendsto (fun k => wedgeMinor (colFrames (g k)) a) atTop (𝓝 (wedgeMinor (colFrames g₀) a)) := by
  have he : ∀ i (r s : Fin m), Tendsto (fun k => (g k i : Matrix (Fin m) (Fin m) ℂ) r s) atTop
      (𝓝 ((g₀ i : Matrix (Fin m) (Fin m) ℂ) r s)) := fun i r s =>
    ((Units.continuous_val.matrix_elem r s).tendsto _).comp (h i)
  unfold wedgeMinor
  split_ifs with hs
  · exact (continuous_id.matrix_det.tendsto _).comp
      (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun c => he _ c _)
  · exact tendsto_const_nhds

/-- Three flags near a generic triple are generic. -/
theorem eventually_isGenericTriple {G : ℕ → Fin 3 → Flag ℂ m} {G₀ : Fin 3 → Flag ℂ m}
    (h : ∀ i, Tendsto (fun k => G k i) atTop (𝓝 (G₀ i))) (hG₀ : IsGenericTriple G₀) :
    ∀ᶠ k in atTop, IsGenericTriple (G k) := by
  choose g₀ hg₀ using fun i => QuotientGroup.mk_surjective (G₀ i)
  obtain rfl : G₀ = fun i => (g₀ i : Flag ℂ m) := funext fun i => (hg₀ i).symm
  choose g hg hlim using fun i => exists_tendsto_coset (h i)
  rw [isGenericTriple_mk_iff] at hG₀
  have hfin : {a : Fin 3 → ℕ | ∑ i, a i = m}.Finite :=
    (Finset.finite_toSet (Finset.Nat.antidiagonalTuple 3 m)).subset fun a ha =>
      Finset.mem_coe.2 (Finset.Nat.mem_antidiagonalTuple.2 ha)
  have hev : ∀ᶠ k in atTop, ∀ a ∈ {a : Fin 3 → ℕ | ∑ i, a i = m},
      wedgeMinor (colFrames fun i => g i k) a ≠ 0 :=
    (eventually_all_finite hfin).2 fun a ha =>
      (tendsto_wedgeMinor (g := fun k i => g i k) hlim a).eventually_ne (hG₀ a ha)
  filter_upwards [hev, eventually_all.2 hg] with k hk hgk
  rw [show G k = fun i => (g i k : Flag ℂ m) from funext fun i => (hgk i).symm,
    isGenericTriple_mk_iff]
  exact hk

/-- The functions of a triangle are continuous at generic triples. -/
theorem tendsto_vertexCoordinate {G : ℕ → Fin 3 → Flag ℂ m} {G₀ : Fin 3 → Flag ℂ m}
    (h : ∀ i, Tendsto (fun k => G k i) atTop (𝓝 (G₀ i))) (hG₀ : IsGenericTriple G₀)
    {a : Fin 3 → ℕ} (ha : ∑ i, a i = m) (hpos : ∀ i, a i ≠ 0) :
    Tendsto (fun k => vertexCoordinate (G k) a) atTop (𝓝 (vertexCoordinate G₀ a)) := by
  choose g₀ hg₀ using fun i => QuotientGroup.mk_surjective (G₀ i)
  obtain rfl : G₀ = fun i => (g₀ i : Flag ℂ m) := funext fun i => (hg₀ i).symm
  choose g hg hlim using fun i => exists_tendsto_coset (h i)
  rw [isGenericTriple_mk_iff] at hG₀
  rw [vertexCoordinate_mk]
  have ht := fun a => tendsto_wedgeMinor (g := fun k i => g i k) hlim a
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  rw [Fin.sum_univ_three] at ha
  refine Tendsto.congr' ((eventually_all.2 hg).mono fun k hk => ?_)
    (Tendsto.div (((ht _).mul (ht _)).mul (ht _)) (((ht _).mul (ht _)).mul (ht _))
      (mul_ne_zero (mul_ne_zero (hG₀ _ ?_) (hG₀ _ ?_)) (hG₀ _ ?_)))
  · beta_reduce
    rw [show G k = fun i => (g i k : Flag ℂ m) from funext fun i => (hk i).symm,
      vertexCoordinate_mk]
    rfl
  all_goals
    simp [Fin.sum_univ_three, Pi.single_apply]
    omega

/-- The functions of an edge are continuous where the triples on both sides of it are generic. -/
theorem tendsto_edgeCoordinate {G : ℕ → Fin 4 → Flag ℂ m} {G₀ : Fin 4 → Flag ℂ m}
    (h : ∀ i, Tendsto (fun k => G k i) atTop (𝓝 (G₀ i)))
    (h₁ : IsGenericTriple ![G₀ 0, G₀ 2, G₀ 3]) (h₂ : IsGenericTriple ![G₀ 0, G₀ 1, G₀ 2])
    {a : ℕ} (ha : 0 < a) (ham : a < m) :
    Tendsto (fun k => edgeCoordinate (G k) a) atTop (𝓝 (edgeCoordinate G₀ a)) := by
  choose g₀ hg₀ using fun i => QuotientGroup.mk_surjective (G₀ i)
  obtain rfl : G₀ = fun i => (g₀ i : Flag ℂ m) := funext fun i => (hg₀ i).symm
  choose g hg hlim using fun i => exists_tendsto_coset (h i)
  rw [edgeCoordinate_mk]
  have ht := fun a => tendsto_wedgeMinor (g := fun k i => g i k) hlim a
  refine Tendsto.congr' ((eventually_all.2 hg).mono fun k hk => ?_)
    (Tendsto.div ((ht _).mul (ht _)) ((ht _).mul (ht _)) (mul_ne_zero ?_ ?_))
  · beta_reduce
    rw [show G k = fun i => (g i k : Flag ℂ m) from funext fun i => (hk i).symm,
      edgeCoordinate_mk]
    rfl
  · have h₁' : IsGenericTriple fun i => ((![g₀ 0, g₀ 2, g₀ 3] i : GL (Fin m) ℂ) : Flag ℂ m) := by
      convert h₁ using 1
      funext i
      fin_cases i <;> rfl
    have e := (isGenericTriple_mk_iff _).1 h₁' ![a - 1, m - a, 1]
      (by simp [Fin.sum_univ_three]; omega)
    rw [wedgeMinor_three _ _ (by simp; omega)] at e
    rw [wedgeMinor_four _ _ (by simp; omega)]
    simpa using e
  · have h₂' : IsGenericTriple fun i => ((![g₀ 0, g₀ 1, g₀ 2] i : GL (Fin m) ℂ) : Flag ℂ m) := by
      convert h₂ using 1
      funext i
      fin_cases i <;> rfl
    have e := (isGenericTriple_mk_iff _).1 h₂' ![a, 1, m - a - 1]
      (by simp [Fin.sum_univ_three]; omega)
    rw [wedgeMinor_three _ _ (by simp; omega)] at e
    rw [wedgeMinor_four _ _ (by simp; omega)]
    simpa using e

/-! ### Coordinates from the flags at the corners -/

variable {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

section Corner

variable {K : Type*} [Field K] {L : FramedLocalSystem K m P}
  {C : F → Fin 3 → idealTriangle → Flag K m}

/-- The coordinates read off from flags at the corners, seen from every point of the triangles. -/
def cornerCoordinates (σ : E → F × Fin 3) (mate : F × Fin 3 → F × Fin 3)
    (C : F → Fin 3 → idealTriangle → Flag K m) : ChartIndex F E m → K :=
  Sum.elim (fun p => vertexCoordinate (fun i => C p.1 i triangleCentre) p.2) fun p =>
    edgeCoordinate ![C (σ p.1).1 (σ p.1).2 (triangleMid (σ p.1).2),
      C (mate (σ p.1)).1 ((mate (σ p.1)).2 + 2) (triangleMid (mate (σ p.1)).2),
      C (σ p.1).1 ((σ p.1).2 + 1) (triangleMid (σ p.1).2),
      C (σ p.1).1 ((σ p.1).2 + 2) (triangleMid (σ p.1).2)] p.2

/-- A system whose flags at the corners of each triangle are generic has coordinates. -/
theorem hasCoordinates_cornerCoordinates (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))
    (hC : ∀ f i y, IsCornerFlag T L f i y (C f i y))
    (hgen : ∀ f, IsGenericTriple fun i => C f i triangleCentre) :
    HasCoordinates T σ L (cornerCoordinates σ mate C) :=
  ⟨fun f => ⟨fun i => C f i triangleCentre, fun i => hC f i _, hgen f, fun _ => rfl⟩, fun e =>
    ⟨hσ e, (mate (σ e)).1, (mate (σ e)).2, (hmate (σ e)).2.symm.trans (hσ e),
      (hmate (σ e)).1.symm, ![C (σ e).1 (σ e).2 (triangleMid (σ e).2),
      C (mate (σ e)).1 ((mate (σ e)).2 + 2) (triangleMid (mate (σ e)).2),
      C (σ e).1 ((σ e).2 + 1) (triangleMid (σ e).2),
      C (σ e).1 ((σ e).2 + 2) (triangleMid (σ e).2)],
      hC _ _ _, hC _ _ _, hC _ _ _, hC _ _ _, fun _ => rfl⟩⟩

/-- Generic flags at the corners of a triangle are generic seen from any point, in any cyclic
order. -/
theorem isGenericTriple_corner [T2Space M] (hC : ∀ f i y, IsCornerFlag T L f i y (C f i y)) {f : F}
    (hgen : IsGenericTriple fun i => C f i triangleCentre) (k : Fin 3) (y : idealTriangle) :
    IsGenericTriple fun i => C f (k + i) y := by
  rw [show (fun i => C f (k + i) y) = fun i =>
    classTransport L.localSystem (T.faceClass f triangleCentre y) • C f (k + i) triangleCentre from
      funext fun i => (hC f _ y).unique ((hC f _ _).move y)]
  exact isGenericTriple_smul (hgen.rotate k) _

/-- The flags at the ends of a side and at the third corner across it are generic if those at the
corners of the triangle across it are. -/
theorem isGenericTriple_across [T2Space M] (hC : ∀ f i y, IsCornerFlag T L f i y (C f i y))
    {f g : F} {k l : Fin 3} (hmate : T.IsMate (f, k) (g, l))
    (hgen : IsGenericTriple fun i => C g i triangleCentre) :
    IsGenericTriple ![C f k (triangleMid k), C g (l + 2) (triangleMid l),
      C f (k + 1) (triangleMid k)] := by
  convert isGenericTriple_corner hC hgen (l + 1) (triangleMid l) using 1
  funext i
  fin_cases i
  · show C f k (triangleMid k) = C g (l + 1 + 0) (triangleMid l)
    rw [add_zero]
    exact (hC f k _).eq_of_isMate hmate (hC g (l + 1) _)
  · show C g (l + 2) (triangleMid l) = C g (l + 1 + 1) (triangleMid l)
    rw [add_assoc]
    rfl
  · show C f (k + 1) (triangleMid k) = C g (l + 1 + 2) (triangleMid l)
    rw [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero]
    exact ((hC g l _).eq_of_isMate hmate.symm (hC f (k + 1) _)).symm

end Corner

/-! ### Limits and coordinates -/

variable {Lseq : ℕ → FramedLocalSystem ℂ m P} {L L' : FramedLocalSystem ℂ m P}
  {xs : ℕ → ChartIndex F E m → ℂ} {x : ChartIndex F E m → ℂ}

/-- **The coordinates are continuous**: a sequence whose limit has coordinates has them in the end,
and they converge to those of the limit. -/
theorem FramedLocalSystem.IsLimit.exists_tendsto_coordinates [CompactSpace M] [T2Space M]
    (hm : 0 < m) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    (h : FramedLocalSystem.IsLimit Lseq L) (hx : HasCoordinates T σ L x) :
    ∃ xs : ℕ → ChartIndex F E m → ℂ, (∀ᶠ k in atTop, HasCoordinates T σ (Lseq k) (xs k)) ∧
      Tendsto xs atTop (𝓝 x) := by
  choose mate hmate using hmate
  obtain ⟨L', hiso, ht, hf⟩ := h
  choose U hU hflat hlim using hf
  choose V hV hflatV using L.flag_flat
  choose p hp using exists_cornerPoint.{u, 0} T
  choose z hz hcorner using fun f i => hp f i _ (inter_mem (hU (p f i)) (hV (p f i)))
  let C : FramedLocalSystem ℂ m P → F → Fin 3 → idealTriangle → Flag ℂ m := fun N f i y =>
    classTransport N.localSystem (T.faceClass f (z f i) y) • N.flag (p f i) (T.faceMap f (z f i))
  have hC : ∀ k f i y, IsCornerFlag T (L' k) f i y (C (L' k) f i y) := fun k f i y =>
    hcorner f i (L' k) (fun a b γ hγ => hflat _ k a b γ fun t => (hγ t).1) y
  have hC₀ : ∀ f i y, IsCornerFlag T L f i y (C L f i y) := fun f i y =>
    hcorner f i L (fun a b γ hγ => hflatV _ a b γ fun t => (hγ t).2) y
  have hCt : ∀ f i y, Tendsto (fun k => C (L' k) f i y) atTop (𝓝 (C L f i y)) := fun f i y =>
    ((continuous_quotient_smul (m := m)).tendsto (quotClass (classTransport L.localSystem
      (T.faceClass f (z f i) y)), L.flag (p f i) (T.faceMap f (z f i)))).comp
        ((ht _ _ ((trianglePath (z f i) y).map (T.faceC f).continuous)).prodMk_nhds
          (hlim (p f i) _ (hz f i).1))
  have := T.finite_faces
  have hgen₀ : ∀ f, IsGenericTriple fun i => C L f i triangleCentre := fun f => by
    obtain ⟨G, hG, hgen, -⟩ := hx.1 f
    rwa [show (fun i => C L f i triangleCentre) = G from
      funext fun i => (hC₀ f i _).unique (hG i)]
  have hgen : ∀ᶠ k in atTop, ∀ f, IsGenericTriple fun i => C (L' k) f i triangleCentre :=
    eventually_all.2 fun f => eventually_isGenericTriple (fun i => hCt f i _) (hgen₀ f)
  obtain rfl : x = cornerCoordinates σ mate (C L) :=
    (isIsomorphic_iff_of_hasCoordinates hm hσ hx
      (hasCoordinates_cornerCoordinates hσ hmate hC₀ hgen₀)).1 (.refl L)
  refine ⟨fun k => cornerCoordinates σ mate (C (L' k)), hgen.mono fun k hk =>
    (hasCoordinates_cornerCoordinates hσ hmate (hC k) hk).of_isIsomorphic hσ (hiso k).symm,
      tendsto_pi_nhds.2 ?_⟩
  rintro (⟨f, a⟩ | ⟨e, a⟩)
  · have ha := Finset.mem_filter.1 a.2
    exact tendsto_vertexCoordinate (fun i => hCt f i _) (hgen₀ f)
      (Finset.Nat.mem_antidiagonalTuple.1 ha.1) ha.2
  · have ha := Finset.mem_Ioo.1 a.2
    refine tendsto_edgeCoordinate (fun i => ?_) ?_ ?_ ha.1 ha.2
    · fin_cases i <;> exact hCt _ _ _
    · convert isGenericTriple_corner hC₀ (hgen₀ (σ e).1) (σ e).2 (triangleMid (σ e).2) using 1
      funext i
      fin_cases i <;> simp
    · exact isGenericTriple_across hC₀ (hmate (σ e)) (hgen₀ _)

/-- Regular functions are continuous on the complex torus. -/
theorem IsRegular.tendsto {I : Type*} {φ : ∀ (K : Type) [Field K], (I → K) → K} (h : IsRegular φ)
    {xs : ℕ → I → ℂ} {x : I → ℂ} (hxs : ∀ k i, xs k i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hlim : Tendsto xs atTop (𝓝 x)) : Tendsto (fun k => φ ℂ (xs k)) atTop (𝓝 (φ ℂ x)) := by
  obtain ⟨p, q, h⟩ := h
  have hc : ∀ r : MvPolynomial I ℤ, Tendsto (fun k => MvPolynomial.aeval (xs k) r) atTop
      (𝓝 (MvPolynomial.aeval x r)) := fun r => by
    have e : ∀ y : I → ℂ, MvPolynomial.aeval y r =
        MvPolynomial.eval y (MvPolynomial.map (algebraMap ℤ ℂ) r) := fun y => by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    simp only [e]
    exact ((MvPolynomial.continuous_eval _).tendsto x).comp hlim
  rw [(h ℂ x hx).2]
  exact ((hc p).div (hc q) (h ℂ x hx).1).congr fun k => (h ℂ _ (hxs k)).2.symm

/-- Regular classes are continuous on the complex torus. -/
theorem IsRegularClass.tendsto {I : Type*}
    {A : ∀ (K : Type) [Field K] (x : I → K), (∀ i, x i ≠ 0) → PGL(m, K)} (h : IsRegularClass A)
    {xs : ℕ → I → ℂ} {x : I → ℂ} (hxs : ∀ k i, xs k i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hlim : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun k => quotClass (A ℂ (xs k) (hxs k))) atTop (𝓝 (quotClass (A ℂ x hx))) := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨_, e⟩ := h ℂ x hx
  choose _ e' using fun k => h ℂ (xs k) (hxs k)
  simp only [e, e']
  exact ((QuotientGroup.continuous_mk (N := Subgroup.center (GL (Fin m) ℂ))).tendsto _).comp
    (tendsto_units_of_tendsto_val (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (hB i j).tendsto hxs hx hlim))

/-- **Systems converge with their coordinates.** -/
theorem isLimit_of_tendsto_coordinates [CompactSpace M] [T2Space M]
    (hm : 0 < m) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    (hxs : ∀ k, HasCoordinates T σ (Lseq k) (xs k)) (hx : HasCoordinates T σ L x)
    (hlim : Tendsto xs atTop (𝓝 x)) : FramedLocalSystem.IsLimit Lseq L := by
  obtain ⟨R, hR, ht, hf, hflat⟩ := exists_regular_system_of_flat.{u, 0} (T := T) hm hσ hmate
  have h0 := hasCoordinates_ne_zero hm hσ hmate hx
  have h0s := fun k => hasCoordinates_ne_zero hm hσ hmate (hxs k)
  have key : FramedLocalSystem.IsLimit (fun k => R ℂ (xs k) (h0s k)) (R ℂ x h0) := by
    refine FramedLocalSystem.isLimit_of_tendsto (fun a b γ => ?_) fun p => ?_
    · exact (ht (Path.Homotopic.Quotient.mk γ)).tendsto h0s h0 hlim
    · obtain ⟨U, hU, hUf⟩ := hflat p
      refine ⟨U, hU, fun k a b γ hγ => hUf ℂ _ (h0s k) a b γ hγ, fun z _ => ?_⟩
      obtain ⟨A, hA, hAz⟩ := hf p z
      simp only [hAz]
      exact ((continuous_quotient_smul (m := m)).tendsto (quotClass (A ℂ x h0), _)).comp
        ((hA.tendsto h0s h0 hlim).prodMk_nhds tendsto_const_nhds)
  exact key.of_isIsomorphic (fun k => isIsomorphic_of_hasCoordinates hm hσ (hR ℂ _ (h0s k)) (hxs k))
    (isIsomorphic_of_hasCoordinates hm hσ (hR ℂ _ h0) hx)

/-- **Systems with coordinates converge precisely when their coordinates do.** -/
theorem isLimit_iff_tendsto_coordinates [CompactSpace M] [T2Space M]
    (hm : 0 < m) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    (hxs : ∀ k, HasCoordinates T σ (Lseq k) (xs k)) (hx : HasCoordinates T σ L x) :
    FramedLocalSystem.IsLimit Lseq L ↔ Tendsto xs atTop (𝓝 x) := by
  refine ⟨fun h => ?_, isLimit_of_tendsto_coordinates hm hσ hmate hxs hx⟩
  obtain ⟨ys, hys, hlim⟩ := h.exists_tendsto_coordinates hm hσ hmate hx
  exact hlim.congr' (hys.mono fun k hk =>
    (isIsomorphic_iff_of_hasCoordinates hm hσ hk (hxs k)).1 (.refl _))

/-- **Systems isomorphic to one system converge to no other that has coordinates.** -/
theorem FramedLocalSystem.IsLimit.isIsomorphic_of_hasCoordinates [CompactSpace M] [T2Space M]
    (hm : 0 < m) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    (h : FramedLocalSystem.IsLimit Lseq L) (hseq : ∀ k, L'.IsIsomorphic (Lseq k))
    (hx : HasCoordinates T σ L x) : L'.IsIsomorphic L := by
  obtain ⟨ys, hys, hlim⟩ := h.exists_tendsto_coordinates hm hσ hmate hx
  obtain ⟨k, hk⟩ := hys.exists
  have hL' : HasCoordinates T σ L' (ys k) := hk.of_isIsomorphic hσ (hseq k).symm
  have e : x = ys k := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hys.mono fun j hj =>
    (isIsomorphic_iff_of_hasCoordinates hm hσ hL' hj).1 (hseq j)))
  exact FockGoncharov.isIsomorphic_of_hasCoordinates hm hσ hL' (e ▸ hx)

end FockGoncharov
