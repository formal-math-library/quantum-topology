/-
Restriction of mapping spaces from a bordism to its ends.
-/
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.HomotopyFinite.MappingRestriction

/-!
# Restriction from a bordism to its ends

The union of the two ends of a collared bordism is cofibred, so restriction of maps to the ends,
and to either end, is a Serre fibration.  The maps out of a gluing are the fibre product of the
maps out of the pieces, equivalent bordisms and disjoint unions give homeomorphic mapping spaces
over the ends, and the two ends of a cylinder are homotopy equivalences of it that are homotopic.

## Main results

* `HomotopyFinite.cofibred_range_endsMap`: the ends are cofibred.
* `HomotopyFinite.isSerreFibration_restrict_outEnd`: restriction to an end is a Serre fibration.
* `HomotopyFinite.exists_gluingHomeomorph`: gluing.
* `HomotopyFinite.exists_equivHomeomorph`: equivalent bordisms.
* `HomotopyFinite.cylinderEquiv`, `HomotopyFinite.pushPull_cylinder`: cylinders.
-/

open DeltaGeneratedQuillen Topology Manifold
open ContinuousMap (compRightContinuousMap compRightContinuousMap_apply)
open scoped unitInterval ContinuousMap ContDiff Manifold

noncomputable section

namespace HomotopyFinite

open Unoriented Unoriented.BordismB

/-- **Extension by given values outside a compact set.**  Along an open embedding into a Hausdorff
space, a map that agrees with `g` outside a compact set extends by `g`. -/
theorem exists_extend_of_isOpenEmbedding {Y W Z : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    [T2Space W] [TopologicalSpace Z] {e : Y → W} (he : IsOpenEmbedding e) {K : Set Y}
    (hK : IsCompact K) (φ : C(Y, Z)) (g : C(W, Z)) (h : ∀ y ∉ K, φ y = g (e y)) :
    ∃ F : C(W, Z), (∀ y, F (e y) = φ y) ∧ ∀ w ∉ e '' K, F w = g w := by
  have hF : ∀ y, Function.extend e φ g (e y) = φ y := fun y => he.injective.extend_apply φ g y
  have hout : ∀ w ∉ e '' K, Function.extend e φ g w = g w := fun w hw => by
    by_cases hr : ∃ y, e y = w
    · obtain ⟨y, rfl⟩ := hr
      rw [hF, h y fun hy => hw ⟨y, hy, rfl⟩]
    · exact Function.extend_apply' _ _ _ hr
  refine ⟨⟨Function.extend e φ g, continuous_iff_continuousAt.2 fun w => ?_⟩, hF, hout⟩
  by_cases hw : w ∈ e '' K
  · obtain ⟨y, -, rfl⟩ := hw
    refine (he.continuousAt_iff).1 ?_
    exact φ.continuous.continuousAt.congr (Filter.Eventually.of_forall fun z => (hF z).symm)
  · exact g.continuous.continuousAt.congr (Filter.eventually_of_mem
      ((hK.image he.continuous).isClosed.isOpen_compl.mem_nhds hw) fun z hz => (hout z hz).symm)

variable {m : ℕ} {M N P : ClosedManifold m}

/-- The collar of the whole boundary. -/
abbrev collar (W : BordismB M N) : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → W.carrier :=
  Manifold.elimCollar W.inCollar W.outCollar

/-- The collar of the whole boundary is continuous. -/
theorem continuous_collar (W : BordismB M N) : Continuous (collar W) :=
  W.isLocalDiffeomorph_collar.contMDiff.continuous

/-- The collar of the whole boundary is an open embedding. -/
theorem isOpenEmbedding_collar (W : BordismB M N) : IsOpenEmbedding (collar W) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_collar W) W.injective_collar
    W.isLocalDiffeomorph_collar.isOpenMap

/-- The two ends of a bordism. -/
def endsMap (W : BordismB M N) : C(M.carrier ⊕ N.carrier, W.carrier) :=
  ⟨fun v => collar W (halfLineMk 0, v), (continuous_collar W).comp (Continuous.prodMk_right _)⟩

/-- The ends are embedded. -/
theorem isEmbedding_endsMap (W : BordismB M N) : IsEmbedding (endsMap W) :=
  ((endsMap W).continuous.isClosedEmbedding fun _ _ h =>
    (Prod.mk.inj (W.injective_collar h)).2).isEmbedding

/-- **The ends of a bordism are cofibred.** -/
theorem cofibred_range_endsMap (W : BordismB M N) : Cofibred (Set.range (endsMap W)) := by
  let s : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → ℝ := fun y => halfLineCoord y.1
  have hs : Continuous s := continuous_halfLineCoord.comp continuous_fst
  have hs0 : ∀ y, 0 ≤ s y := fun y => halfLineCoord_nonneg _
  let K : Set (EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier)) :=
    (halfLineMk '' Set.Icc 0 2) ×ˢ Set.univ
  have hKc : IsCompact K := (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  have hK : ∀ y, s y ≤ 2 → y ∈ K := fun y hy =>
    ⟨⟨s y, ⟨hs0 y, hy⟩, halfLineMk_coord y.1⟩, Set.mem_univ _⟩
  obtain ⟨u, hue, huo⟩ := exists_extend_of_isOpenEmbedding (isOpenEmbedding_collar W) hKc
    (⟨fun y => clampI (s y), continuous_clampI.comp hs⟩) (ContinuousMap.const _ (1 : I))
    (fun y hy => clampI_of_one_le (by
      by_contra h
      exact hy (hK y (by linarith [not_le.1 h]))))
  let η : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → I → ℝ := fun y t =>
    s y - (t : ℝ) * min 1 (max 0 (2 - s y))
  let φ : C((EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier)) × I, W.carrier) :=
    ⟨fun q => collar W (halfLineMk (η q.1 q.2), q.1.2), (continuous_collar W).comp
      ((continuous_halfLineMk.comp ((hs.comp continuous_fst).sub
        ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.min
          (continuous_const.max (continuous_const.sub (hs.comp continuous_fst))))))).prodMk
        (continuous_snd.comp continuous_fst))⟩
  have hfix : ∀ y t, (t = 0 ∨ 2 ≤ s y) → φ (y, t) = collar W y := fun y t h => by
    have e : η y t = s y := by
      rcases h with rfl | h
      · simp [η]
      · simp [η, max_eq_left (show 2 - s y ≤ 0 by linarith)]
    show collar W (halfLineMk (η y t), y.2) = collar W y
    rw [e, halfLineMk_coord]
  obtain ⟨h, hhe, hho⟩ := exists_extend_of_isOpenEmbedding
    ((isOpenEmbedding_collar W).prodMap (IsOpenEmbedding.id (X := I))) (hKc.prod isCompact_univ)
    φ ContinuousMap.fst (fun q hq => hfix q.1 q.2 (Or.inr (by
      by_contra h'
      exact hq ⟨hK q.1 (le_of_not_ge h'), Set.mem_univ _⟩)))
  have hcase : ∀ w, (∃ y, collar W y = w) ∨ (u w = 1 ∧ ∀ t, h (w, t) = w) := fun w => by
    by_cases hw : ∃ y, collar W y = w
    · exact Or.inl hw
    · refine Or.inr ⟨huo w fun ⟨y, _, hy⟩ => hw ⟨y, hy⟩, fun t => hho (w, t) ?_⟩
      rintro ⟨⟨y, t'⟩, -, hy⟩
      exact hw ⟨y, congrArg Prod.fst hy⟩
  have hu : ∀ y, u (collar W y) = clampI (s y) := hue
  have hh : ∀ y t, h (collar W y, t) = φ (y, t) := fun y t => hhe (y, t)
  refine ⟨u, h, fun w => ?_, ?_, fun w => ⟨fun hw => ?_, ?_⟩, fun w t hwt => ?_⟩
  · rcases hcase w with ⟨y, rfl⟩ | ⟨-, h2⟩
    exacts [(hh y 0).trans (hfix y 0 (Or.inl rfl)), h2 0]
  · rintro _ ⟨v, rfl⟩ t
    show h (collar W (halfLineMk 0, v), t) = collar W (halfLineMk 0, v)
    rw [hh]
    show collar W (halfLineMk (η (halfLineMk 0, v) t), v) = _
    refine congrArg (fun z => collar W (z, v)) (halfLine_ext ?_)
    simp only [η, s, halfLineCoord_mk, max_self, zero_sub, sub_zero]
    refine max_eq_right (neg_nonpos.2 (mul_nonneg t.2.1 (le_min zero_le_one (le_max_left _ _))))
  · rcases hcase w with ⟨y, rfl⟩ | ⟨h1, -⟩
    · rw [hu, clampI_eq_zero_iff] at hw
      refine ⟨y.2, ?_⟩
      show collar W (halfLineMk 0, y.2) = collar W y
      rw [← le_antisymm hw (hs0 y), halfLineMk_coord]
    · exact absurd (h1.symm.trans hw) one_ne_zero
  · rintro ⟨v, rfl⟩
    show u (collar W (halfLineMk 0, v)) = 0
    rw [hu]
    exact clampI_of_nonpos (by simp [s])
  · rcases hcase w with ⟨y, rfl⟩ | ⟨h1, -⟩
    · refine ⟨y.2, ?_⟩
      rw [hh]
      show collar W (halfLineMk 0, y.2) = collar W (halfLineMk (η y t), y.2)
      refine congrArg (fun z => collar W (z, y.2)) (halfLine_ext ?_)
      rw [hu] at hwt
      have hlt : s y < t := by
        have h' : (clampI (s y) : ℝ) < t := hwt
        rw [coe_clampI] at h'
        rcases le_total (1 : ℝ) (s y) with h1 | h1
        · rw [min_eq_left h1] at h'
          linarith [le_max_right (0 : ℝ) 1, t.2.2]
        · rw [min_eq_right h1] at h'
          linarith [le_max_right (0 : ℝ) (s y)]
      have h1 : min (1 : ℝ) (max 0 (2 - s y)) = 1 :=
        min_eq_left (le_max_of_le_right (by linarith [t.2.2]))
      simp only [halfLineCoord_mk, η, h1, mul_one, max_self]
      exact (max_eq_right (by linarith)).symm
    · rw [h1] at hwt
      exact absurd hwt (not_lt.2 t.2.2)

variable (T : Type*) [TopologicalSpace T]

/-- **Restriction to the two ends is a Serre fibration.** -/
theorem isSerreFibration_restrict_endsMap (W : BordismB M N) :
    IsSerreFibration (compRightContinuousMap T (endsMap W)) :=
  isSerreFibration_restrict _ (isEmbedding_endsMap W) (cofibred_range_endsMap W)

/-- **Restriction to the outgoing end is a Serre fibration.** -/
theorem isSerreFibration_restrict_outEnd (W : BordismB M N) :
    IsSerreFibration (compRightContinuousMap T (outEnd W)) :=
  isSerreFibration_comp (isSerreFibration_restrict_endsMap T W)
    (isSerreFibration_comp (isSerreFibration_homeomorph (mappingSpaceSum _ _ T))
      isSerreFibration_snd)

/-- **Restriction to the incoming end is a Serre fibration.** -/
theorem isSerreFibration_restrict_inEnd (W : BordismB M N) :
    IsSerreFibration (compRightContinuousMap T (inEnd W)) :=
  isSerreFibration_comp (isSerreFibration_restrict_endsMap T W)
    (isSerreFibration_comp (isSerreFibration_homeomorph (mappingSpaceSum _ _ T))
      isSerreFibration_fst)

/-- **Gluing**: maps out of a gluing are the fibre product, over the middle manifold, of the maps
out of the two bordisms. -/
theorem exists_gluingHomeomorph {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∃ e : C(X.carrier, T) ≃ₜ {z : C(W₂.carrier, T) × C(W₁.carrier, T) //
        compRightContinuousMap T (inEnd W₂) z.1 = compRightContinuousMap T (outEnd W₁) z.2},
      (∀ F, compRightContinuousMap T (inEnd X) F = compRightContinuousMap T (inEnd W₁) (e F).1.2) ∧
        ∀ F, compRightContinuousMap T (outEnd X) F =
            compRightContinuousMap T (outEnd W₂) (e F).1.1 := by
  refine ⟨mappingSpaceFibreProduct T ⟨j₁, h.continuous_left⟩ ⟨j₂, h.continuous_right⟩
    (outEnd W₁) (inEnd W₂) (ContinuousMap.ext fun y => h.seam y) (fun f g hfg => ?_)
    h.range_union, fun F => ?_, fun F => ?_⟩
  · have hag : ∀ y, f (W₁.outCollar (halfLineMk 0, y)) = g (W₂.inCollar (halfLineMk 0, y)) :=
      fun y => (DFunLike.congr_fun hfg y).symm
    exact ⟨⟨h.desc f g, h.continuous_desc hag f.continuous g.continuous⟩,
      ContinuousMap.ext fun w => h.desc_left _ _ w,
      ContinuousMap.ext fun w => h.desc_right hag w⟩
  · exact ContinuousMap.ext fun x => (congrArg F (h.inCollar_zero x)).symm
  · exact ContinuousMap.ext fun x => (congrArg F (h.outCollar_zero x)).symm

/-- **Equivalent bordisms** have homeomorphic mapping spaces over the ends. -/
theorem exists_equivHomeomorph {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ e : C(W'.carrier, T) ≃ₜ C(W.carrier, T),
      (∀ F, compRightContinuousMap T (inEnd W') F = compRightContinuousMap T (inEnd W) (e F)) ∧
        ∀ F, compRightContinuousMap T (outEnd W') F =
            compRightContinuousMap T (outEnd W) (e F) := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  refine ⟨ψ.toHomeomorph.symm.arrowCongr (Homeomorph.refl T), fun F => ?_, fun F => ?_⟩
  · exact ContinuousMap.ext fun x => (congrArg F (hin (halfLineMk 0, x) (by
      simpa [halfLineMk] using hε))).symm
  · exact ContinuousMap.ext fun x => (congrArg F (hout (halfLineMk 0, x) (by
      simpa [halfLineMk] using hε'))).symm

/-- The incoming end of a cylinder. -/
theorem inEnd_cylinder_apply (x : M.carrier) :
    inEnd (cylinder M) x = ((⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1), x) := by
  show _root_.BordismB.cylinderInCollar M.carrier (halfLineMk 0, x) = _
  simp [_root_.BordismB.cylinderInCollar, _root_.BordismB.collarProfile]

/-- The outgoing end of a cylinder. -/
theorem outEnd_cylinder_apply (x : M.carrier) :
    outEnd (cylinder M) x = ((⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1), x) := by
  show _root_.BordismB.cylinderOutCollar M.carrier (halfLineMk 0, x) = _
  simp [_root_.BordismB.cylinderOutCollar, _root_.BordismB.collarProfile]

/-- The two ends of a cylinder are homotopic. -/
def cylinderHomotopy (M : ClosedManifold m) :
    (inEnd (cylinder M)).Homotopy (outEnd (cylinder M)) where
  toFun q := ((q.1, q.2) : Set.Icc (0 : ℝ) 1 × M.carrier)
  continuous_toFun := continuous_fst.prodMk continuous_snd
  map_zero_left x := (inEnd_cylinder_apply x).symm
  map_one_left x := (outEnd_cylinder_apply x).symm

/-- The outgoing end of a cylinder is a homotopy equivalence. -/
def cylinderEquiv (M : ClosedManifold m) : M.carrier ≃ₕ (cylinder M).carrier where
  toFun := outEnd (cylinder M)
  invFun := ⟨fun z : Set.Icc (0 : ℝ) 1 × M.carrier => z.2, continuous_snd⟩
  left_inv := by
    have e : (ContinuousMap.comp (⟨fun z : Set.Icc (0 : ℝ) 1 × M.carrier => z.2, continuous_snd⟩ :
        C((cylinder M).carrier, M.carrier)) (outEnd (cylinder M))) = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => by
        show (outEnd (cylinder M) x : Set.Icc (0 : ℝ) 1 × M.carrier).2 = x
        rw [outEnd_cylinder_apply]
    rw [e]
  right_inv := ⟨{
    toFun := fun q : I × (Set.Icc (0 : ℝ) 1 × M.carrier) =>
      (((⟨max (q.2.1 : ℝ) (1 - (q.1 : ℝ)), le_max_of_le_left q.2.1.2.1,
          max_le q.2.1.2.2 (by linarith [q.1.2.1])⟩ : Set.Icc (0 : ℝ) 1), q.2.2) :
        Set.Icc (0 : ℝ) 1 × M.carrier)
    continuous_toFun := ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))
    map_zero_left := fun z => by
      refine Eq.trans ?_ (outEnd_cylinder_apply _).symm
      refine Prod.ext (Subtype.ext ?_) rfl
      show max _ (1 - ((0 : I) : ℝ)) = 1
      simpa using (z : Set.Icc (0 : ℝ) 1 × M.carrier).1.2.2
    map_one_left := fun z => Prod.ext (Subtype.ext (by
      show max _ (1 - ((1 : I) : ℝ)) = _
      simpa using (z : Set.Icc (0 : ℝ) 1 × M.carrier).1.2.1)) rfl }⟩

variable {K : Type*} [Field K] [CharZero K]

/-- **Cylinders act as identities.** -/
theorem pushPull_cylinder (hC : HasFiniteTotalHomotopy C((cylinder M).carrier, T))
    (hM : HasFiniteTotalHomotopy C(M.carrier, T)) (f : ZerothHomotopy C(M.carrier, T) → K) :
    pushPull (compRightContinuousMap T (inEnd (cylinder M))) (compRightContinuousMap T (outEnd
        (cylinder M))) f = f := by
  funext β
  have hbij : IsPiBijective (compRightContinuousMap T (outEnd (cylinder M))) :=
    isPiBijective_of_homotopyEquiv (restrictHomotopyEquiv T (cylinderEquiv M))
  obtain ⟨D, rfl⟩ := hbij.1.2 β
  rw [pushPull_of_isPiBijective (isSerreFibration_restrict_outEnd T _) hC hM hbij,
    pi0Map_eq_of_homotopy (restrictHomotopy T (cylinderHomotopy M))]

/-- Maps out of a disjoint union of bordisms are pairs of maps, compatibly with the ends. -/
theorem exists_sumHomeomorph {M' N' : ClosedManifold m} (W : BordismB M N) (W' : BordismB M' N') :
    ∃ e : C((BordismB.sum W W').carrier, T) ≃ₜ C(W.carrier, T) × C(W'.carrier, T),
      (∀ F, mappingSpaceSum M.carrier M'.carrier T (compRightContinuousMap T (inEnd (BordismB.sum
          W W')) F) =
          (compRightContinuousMap T (inEnd W) (e F).1,
              compRightContinuousMap T (inEnd W') (e F).2)) ∧
        ∀ F, mappingSpaceSum N.carrier N'.carrier T (compRightContinuousMap T (outEnd
            (BordismB.sum W W')) F) =
          (compRightContinuousMap T (outEnd W) (e F).1,
              compRightContinuousMap T (outEnd W') (e F).2) :=
  ⟨mappingSpaceSum W.carrier W'.carrier T, fun _ => rfl, fun _ => rfl⟩

end HomotopyFinite
