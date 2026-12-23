/-
Seifert decompositions with given slopes, and the fibrations that come from decompositions.
-/
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Decomposition
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Links2.Proofs.Manifold.OrientedHomeomorphism
import Canon.Lemmas.Links2.Proofs.Manifold.OrientedSmoothing
import Canon.Lemmas.Links2.Proofs.Seifert.Decomposition
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.Manifold3.SeifertFibred.Transport

/-!
# Which Seifert fibrations come from decompositions

The Seifert decompositions of the proofs exist over every genus and for all coprime slopes with sum
zero: they arise by surgery along circles of the product of a closed surface with the circle.  As
Seifert fibrations are classified by their invariants, a fibration of a closed connected oriented
3-manifold comes from a decomposition, up to an orientation-preserving homeomorphism of the
manifold, exactly when its base is orientable and its Euler number is zero.

## Main results

* `Published2.Links.Seifert.exists_decomposition`: decompositions with given genus and slopes.
* `Published2.Links.Seifert.exists_decomposition_iff`: the fibrations of decompositions.
-/

open Set Function Topology Manifold3 Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Seifert

/-- A map that is smooth and preserves orientation on an open set, read on that set, is smooth and
preserves orientation at its points. -/
private theorem contMDiffAt_preservesAt {Y M : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
    {U : TopologicalSpace.Opens Y} {g : Y → M}
    (hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : U => g y)
    (hgo : ∃ oU : Manifold.Orientation (𝓡 3) U,
      (∀ y : U, oU.PreservesAt oY Subtype.val y) ∧
        ∀ y : U, oU.PreservesAt oM (fun y : U => g y) y)
    {x : Y} (hx : x ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x ∧ oY.PreservesAt oM g x := by
  obtain ⟨oU, hv, hg'⟩ := hgo
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x :=
    contMDiffAt_subtype_iff.1 (hgs (⟨x, hx⟩ : U))
  exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    (hv (⟨x, hx⟩ : U)) (hg' ⟨x, hx⟩) (h1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩

/-- A surface has any number of disjoint discs. -/
theorem exists_disjoint_discs (S : ClosedOrientedManifold 2) (x : S.carrier) (n : ℕ) :
    ∃ c : Fin n → ℂ → S.carrier, (∀ i, IsPositiveDiscChart S (c i)) ∧
      Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := by
  obtain ⟨d, hd, -⟩ := exists_isPositiveDiscChart S x Filter.univ_mem
  let y : Fin n → S.carrier := fun i => d (i : ℕ)
  have hy : Injective y := fun i j h => Fin.ext (by exact_mod_cast hd.injective h)
  obtain ⟨U, hU, hd⟩ := (finite_range y).t2_separation
  choose c hc h0 hr using fun i =>
    exists_isPositiveDiscChart S (y i) ((hU (y i)).2.mem_nhds (hU (y i)).1)
  exact ⟨c, hc, fun i j h =>
    (hd ⟨i, rfl⟩ ⟨j, rfl⟩ (hy.ne h)).mono (hr i) (hr j)⟩

/-- **Seifert decompositions exist** over every genus and for all finite families of coprime slopes
with sum zero. -/
theorem exists_decomposition (g : ℕ) {s : Multiset (ℕ × ℤ)}
    (hs : ∀ x ∈ s, 0 < x.1 ∧ IsCoprime (x.1 : ℤ) x.2)
    (h0 : (s.map fun x => (x.2 / x.1 : ℚ)).sum = 0) :
    ∃ (N : ClosedOrientedManifold 3) (D : SeifertDecomposition N), D.genus = g ∧
      Finset.univ.val.map (fun i => (D.p i, D.q i)) = s := by
  obtain ⟨n, x, rfl⟩ : ∃ (n : ℕ) (x : Fin n → ℕ × ℤ), Finset.univ.val.map x = s := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  have hx := fun i => hs (x i) (Multiset.mem_map_of_mem x (Finset.mem_univ i))
  rw [Multiset.map_map] at h0
  have : Nonempty (StandardCollar.surface g).carrier :=
    inferInstanceAs (Nonempty (HandlebodyProfile.Surface g))
  obtain ⟨c, hc, hdisj⟩ :=
    exists_disjoint_discs (StandardCollar.surface g) (Classical.arbitrary _) n
  obtain ⟨P, d, hd⟩ := Manifold.Orientation.exists_closedOrientedManifold_other (m := 3)
    (by simp) (Manifold.Orientation.ofOther
      ((StandardCollar.surface g).orientation.prod TQFT.circleOrientation))
  rw [Manifold.Orientation.preserves_ofOther_iff] at hd
  have hl : IsFramedLinkTubes P.orientation fun i x => d (c i x.2, x.1) :=
    { tube := fun i => StandardCollar.isOrientedTube_disc d hd (hc i)
      disjoint := fun i j h => by
        refine disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, h'⟩
        exact disjoint_left.1 (hdisj h) ⟨x.2, rfl⟩ ⟨y.2, congrArg Prod.fst (d.injective h')⟩
      finite := inferInstance }
  obtain ⟨L, T, hT, hTc, -⟩ := IsFramedLinkTubes.exists_tube
    (o := Manifold.Orientation.ofOther P.orientation) hl
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    (BordismB.ClosedOrientedManifold.ofOther P) T hT fun i => (hx i).2
  obtain ⟨f, hf⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  obtain ⟨-, -, h, r, a, he, hes, heo, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := id hf
  obtain ⟨K, T', e', hT', -⟩ := SurgeryData.exists_dual he hes heo hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hTi : ∀ i t w, T i (t, w) = d (c i w, Circle.exp t) := fun i t w => by
    rw [hTc i]
    rfl
  have hmem : ∀ y : (StandardCollar.surface g).carrier × Circle, d y ∈ L.complement ↔
      y.1 ∉ range fun i => c i 0 := fun y => by
    rw [Knot.Link.mem_complement]
    refine ⟨?_, fun h i t e => h ⟨i, ?_⟩⟩
    · rintro h ⟨i, hi⟩
      obtain ⟨t, ht⟩ := Circle.exp_surjective y.2
      exact h i t (by rw [← T.core, hTi, ht, show c i 0 = y.1 from hi])
    · rw [← T.core, hTi] at e
      exact congrArg Prod.fst (d.injective e)
  have hc0 : ∀ i v, v ≠ 0 → c i v ∉ range fun i => c i 0 := by
    rintro i v hv ⟨k, hk⟩
    by_cases h : k = i
    · subst h
      exact hv ((hc k).injective hk).symm
    · exact disjoint_left.1 (hdisj h) ⟨0, rfl⟩ ⟨v, hk.symm⟩
  have hT'o : T'.PreservesOrientation N.orientation := fun i => by
    rw [show T' i = h i from funext (hT' i)]
    exact hho i
  have htube : ∀ i (z w : Circle) (ρ : ℝ), 0 < ρ → T'.circleTube i (z, ρ * w) =
      f (d (c i (ρ * ((w ^ (x i).1 * z ^ r i : Circle) : ℂ)), w ^ (x i).2 * z ^ a i)) :=
    fun i z w ρ hρ => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      have hexp : ∀ θ : ℝ, Complex.exp ((Real.log ρ : ℂ) + θ * Complex.I) = ρ * Circle.exp θ :=
        fun θ => by rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Circle.coe_exp]
      have e := hglue i ⟨d (c i (ρ * ((Circle.exp θ ^ (x i).1 * Circle.exp t ^ r i : Circle) : ℂ)),
        Circle.exp θ ^ (x i).2 * Circle.exp t ^ a i), (hmem _).2 (hc0 i _ (mul_ne_zero
          (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)))⟩ t (Real.log ρ) θ (by
        rw [hTi, hexp]
        simp [Circle.exp_add])
      rw [T'.circleTube_exp, hT', ← hexp]
      exact e.symm
  let D : SeifertDecomposition N.toOther :=
    { genus := g
      count := n
      p := fun i => (x i).1
      q := fun i => (x i).2
      a := a
      b := r
      chart := c
      trivialisation := fun x => f (d x)
      tube := T'.circleTube
      p_pos := fun i => (hx i).1
      det_eq_one := fun i => by linear_combination hdet i
      eulerNumber_eq_zero := h0
      isPositiveDiscChart := hc
      disjoint_chart := hdisj
      injOn := fun x hx y hy h => d.injective (hf.injOn ((hmem x).2 hx.1) ((hmem y).2 hy.1) h)
      isOrientedTube_trivialisation := fun c' hc' hD => by
        refine (StandardCollar.isOrientedTube_disc d hd hc').comp_of_subset (ψ := f)
          (U := L.complement) ?_ hf.injOn (fun x hx => ?_) fun x hx => ?_
        · rintro _ ⟨x, rfl⟩
          exact (hmem _).2 fun ⟨i, hi⟩ => hD i ⟨x.2, hi.symm⟩
        · exact (contMDiffAt_preservesAt (g := f) hes heo hx).2.isLocalDiffeomorphAt
            BoundarylessManifold.isInteriorPoint (by
              filter_upwards [L.complement.isOpen.mem_nhds hx] with y hy
              exact (contMDiffAt_preservesAt (g := f) hes heo hy).1)
        · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
            (contMDiffAt_preservesAt (g := f) hes heo hx).2
      isOrientedTube := fun i => by
        rw [T'.range_circleTube_core]
        exact T'.isOrientedTube_circleTube hT'o i
      tube_eq := htube
      core_notMem := fun i z => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        rw [T'.circleTube_exp, hT']
        rintro ⟨x, hx, e⟩
        exact hcore i t ⟨⟨d x, (hmem x).2 hx.1⟩, e⟩
      disjoint_core := fun i j hij =>
        (T'.disjoint_range_circleTube hij).mono (range_subset_iff.2 fun _ => mem_range_self _)
          (range_subset_iff.2 fun _ => mem_range_self _)
      cover := by
        refine eq_univ_of_forall fun m => ?_
        rcases hcov.superset (mem_univ m) with ⟨y, rfl⟩ | hm
        · exact .inl ⟨d.symm y, ⟨(hmem _).1 (by simp), mem_univ _⟩, by simp⟩
        · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm
          rw [← hT', ← T'.circleTube_exp]
          rcases eq_or_ne w 0 with rfl | hw
          · exact .inr (mem_iUnion.2 ⟨i, _, rfl⟩)
          · rw [← Jordan.norm_mul_dir hw, htube i _ _ _ (norm_pos_iff.2 hw)]
            exact .inl (mem_image_of_mem (fun x => f (d x)) (mk_mem_prod (hc0 i _ (mul_ne_zero
              (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) (Circle.coe_ne_zero _)))
                (mem_univ _))) }
  exact ⟨_, D, rfl, rfl⟩

/-- A decomposition is carried along an orientation-preserving diffeomorphism. -/
def mapDecomposition {M N : ClosedOrientedManifold 3} (D : SeifertDecomposition N)
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hΦ : IsOrientationPreserving N.orientation M.orientation Φ) : SeifertDecomposition M :=
  { D with
    trivialisation := Φ ∘ D.trivialisation
    tube := fun i => Φ ∘ D.tube i
    injOn := Φ.injective.comp_injOn D.injOn
    isOrientedTube_trivialisation := fun c hc hD =>
      (D.isOrientedTube_trivialisation c hc hD).comp_of_subset (subset_univ _) Φ.injective.injOn
        (fun x _ => Φ.isLocalDiffeomorph x) fun x _ => hΦ x
    isOrientedTube := fun i => (D.isOrientedTube i).comp_of_subset (subset_univ _)
      Φ.injective.injOn (fun x _ => Φ.isLocalDiffeomorph x) fun x _ => hΦ x
    tube_eq := fun i z w r hr => congrArg Φ (D.tube_eq i z w r hr)
    core_notMem := by
      rintro i z ⟨x, hx, e⟩
      exact D.core_notMem i z ⟨x, hx, Φ.injective e⟩
    disjoint_core := fun i j h => by
      have := disjoint_image_of_injective Φ.injective (D.disjoint_core h)
      rwa [← range_comp, ← range_comp] at this
    cover := eq_univ_of_forall fun m => by
      rcases D.cover.superset (mem_univ (Φ.symm m)) with ⟨x, hx, e⟩ | h
      · exact .inl ⟨x, hx, (congrArg Φ e).trans (Φ.apply_symm_apply m)⟩
      · obtain ⟨i, z, e⟩ := mem_iUnion.1 h
        exact .inr (mem_iUnion.2 ⟨i, z, (congrArg Φ e).trans (Φ.apply_symm_apply m)⟩) }

/-- **The fibrations of decompositions.**  A Seifert fibration with the invariants `I` of a closed
connected oriented 3-manifold is carried to the circles and cores of some Seifert decomposition, by
an orientation-preserving homeomorphism of the manifold, exactly when its base is orientable and its
Euler number is zero. -/
theorem exists_decomposition_iff {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {S : SeifertFibration M.carrier} {I : SeifertSymbol}
    (hI : S.HasInvariants (Manifold.Orientation.ofOther M.orientation) I) :
    (∃ (D : SeifertDecomposition M) (k : M.carrier ≃ₜ M.carrier),
      (Manifold.Orientation.ofOther M.orientation).HomeomorphPreserves
        (Manifold.Orientation.ofOther M.orientation) k ∧
      ∀ x y, S.fibres x y ↔ OnOneCircle D (k x) (k y)) ↔
    I.orientableBase = true ∧ Published3.Seifert.symbolEulerNumber I = 0 := by
  constructor
  · rintro ⟨D, k, hk, hkS⟩
    obtain ⟨S', I', hS', hI', hS'I', h0⟩ := exists_hasInvariants_decomposition D
    have h := (hS'I'.iff (I' := I)).1
      (hI.of_homeomorph k (fun x y => (hkS x y).trans (hS' _ _).symm) hk)
    refine ⟨h.1.trans (by rw [hI']), ?_⟩
    rw [← h0, Published3.Seifert.symbolEulerNumber, h.2.2.2, Published3.Seifert.symbolEulerNumber]
  · rintro ⟨hb, h0⟩
    have hs : ∀ x ∈ (1, I.b) ::ₘ I.pairs, 0 < x.1 ∧ IsCoprime (x.1 : ℤ) x.2 := fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact ⟨one_pos, isCoprime_one_left⟩
      · have := hI.two_le_and_isCoprime hx
        exact ⟨by omega, this.2⟩
    have h1 : ∀ x ∈ I.pairs, x.1 ≠ 1 := fun x hx => by
      have := (hI.two_le_and_isCoprime hx).1
      omega
    have key : ∀ {N : ClosedOrientedManifold 3} (D : SeifertDecomposition N), D.genus = I.genus →
        Finset.univ.val.map (fun i => (D.p i, D.q i)) = (1, I.b) ::ₘ I.pairs →
          ∃ S' : SeifertFibration N.carrier, (∀ x y, S'.fibres x y ↔ OnOneCircle D x y) ∧
            S'.HasInvariants (Manifold.Orientation.ofOther N.orientation) I := by
      intro N D hg hD
      obtain ⟨S', I', hS', hI', hS'I', -⟩ := exists_hasInvariants_decomposition D
      refine ⟨S', hS', ?_⟩
      convert hS'I'
      rw [hI']
      refine SeifertSymbol.ext ?_ hb hg.symm ?_
      · calc I.b = (((Finset.univ.val.map fun i => (D.p i, D.q i)).filter
              fun x => x.1 = 1).map Prod.snd).sum := by
              rw [hD]
              simp [Multiset.filter_eq_nil.2 h1]
          _ = ∑ i with D.p i = 1, D.q i := by
              rw [Multiset.filter_map, Multiset.map_map]
              rfl
      · calc I.pairs = (Finset.univ.val.map fun i => (D.p i, D.q i)).filter fun x => x.1 ≠ 1 := by
              rw [hD, Multiset.filter_cons_of_neg _ (by simp), Multiset.filter_eq_self.2 h1]
          _ = _ := by
              rw [Multiset.filter_map]
              rfl
    obtain ⟨N, D, hg, hD⟩ := exists_decomposition I.genus hs (by
      rw [Published3.Seifert.symbolEulerNumber, neg_eq_zero] at h0
      simpa using h0)
    have := connectedSpace_of_decomposition D
    obtain ⟨S₁, -, hS₁⟩ := key D hg hD
    obtain ⟨k, hk, -⟩ := hS₁.exists_homeomorph hI
    obtain ⟨Φ, hΦ⟩ := OrientedSmoothing.exists_diffeomorph k
    let D' := mapDecomposition D Φ (hΦ N.orientation M.orientation
      ((OrientedHomeomorphism.isTopologicallyOrientationPreserving_iff _ _ _).2 hk))
    obtain ⟨S₂, h₂, hS₂⟩ := key D' hg hD
    obtain ⟨k, hk, hkS⟩ := hI.exists_homeomorph hS₂
    exact ⟨D', k, hk, fun x y => (hkS x y).trans (h₂ _ _)⟩

end Published2.Links.Seifert
