/-
Surfaces that turn closed boundaries into open ones exist.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarPieces
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs

/-!
# Every boundary type can be capped

## Main results

* `FurtherNotions.CircleCapping.exists_isCapping`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open ChainFactorization
open FurtherNotions.OpenClosedModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L}

/-- The components of a capping surface. -/
def capPiece {c o : ℕ} : Fin c ⊕ Fin o → Opens (EuclideanHalfSpace 2)
  | .inl _ => ⟨annulus 1, isOpen_annulus 1⟩
  | .inr _ => halfAnnulus

/-- Every boundary type can be capped. -/
theorem exists_isCapping (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen)
    (hc : ∀ k, β.1.src (e (.inl k)) = β.1.tgt (e (.inl k)))
    (hs : ∀ k, β.1.src (e (.inr k)) = α.src k) (ht : ∀ k, β.1.tgt (e (.inr k)) = α.tgt k) :
    ∃ (A : OpenClosedFamily α β.1 0) (g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier),
      IsCapping A e g := by
  have : IsEmpty (Fin β.1.numClosed) := OpenClosedFamily.isEmpty_closed β
  have hpre : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, PreconnectedSpace (capPiece k) := by
    rintro (k | k)
    · exact isPreconnected_iff_preconnectedSpace.1 (isPreconnected_annulus (by norm_num))
    · exact inferInstanceAs (PreconnectedSpace halfAnnulus)
  have h17 : ∀ {k : Fin α.numClosed} (z : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)),
      ‖z.1.1‖ < 17 := fun {k} z => by
    have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have h2 := norm_sub_norm_le z.1.1 !₂[9, 0]
    have h3 : ‖z.1.1 - !₂[9, 0]‖ < 8 := z.2.2
    linarith
  let c : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, collar k → capPiece k
    | .inl k, z => ⟨z.1, z.2.1, (h17 z).trans (by norm_num)⟩
    | .inr _, z => z
  let D : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, halfAnnulus → capPiece k
    | .inl _, z => ⟨dilate z.1, mem_annulus_of_norm (by norm_num)
        (by rw [norm_dilate]; linarith [z.2.1]) (by rw [norm_dilate]; linarith [z.2.2])⟩
    | .inr _, z => z
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have hcol : ∀ {V W : Opens (EuclideanHalfSpace 2)} {f : V → W} {r : ℝ} (hr : 0 < r) (E : Set V),
      (∀ z, (f z).1.1 = r • z.1.1) → IsCollar (n := 0)
        (fun _ (x : W) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => f) E :=
    fun {V W f r} hr E h =>
      have h' : ∀ z, (f z).1 = affineMap 0 r hr.le z.1 := fun z => Subtype.ext <| by
        rw [h]
        show r • z.1.1 = realPoint 0 + r • z.1.1
        rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], zero_add]
      ⟨isEmbeddingFamily_of_coe_eq_affineMap hr h' 0,
        fun _ => mfderiv_planeI_of_coe_eq_affineMap hr h', fun _ _ _ _ => rfl⟩
  have hcc : ∀ k, IsCollar (n := 0) (fun _ (x : capPiece k) =>
      (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => c k) {z | collarRadius k z < 2} := by
    rintro (k | k) <;> exact hcol one_pos _ fun z => (one_smul _ _).symm
  have hDc : ∀ k, IsCollar (n := 0) (fun _ (x : capPiece k) =>
      (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => D k) {z | 4 < ‖z.1.1‖} := by
    rintro (k | k)
    · exact hcol (r := 20) (by norm_num) _ fun z => rfl
    · exact hcol one_pos _ fun z => (one_smul _ _).symm
  have hci : ∀ {k} (z : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)),
      ‖(c (.inl k) z).1.1 - !₂[9, 0]‖ = collarRadius (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) z :=
    fun _ => rfl
  have hDi : ∀ {k} (z : halfAnnulus), ‖(D (.inl k) z).1.1‖ = 20 * ‖z.1.1‖ := fun z =>
    norm_dilate z.1
  have hval : ∀ {k : Fin α.numClosed ⊕ Fin α.numOpen}, Continuous fun x : capPiece k => x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hct : ∀ k, Tendsto (c k) (comap (fun z => collarRadius k z) (𝓝[>] 1))
      (cocompact (capPiece k)) := by
    rintro (k | k)
    · exact HalfDiscs.tendsto_cocompact_of_comp _ (hval.sub continuous_const).norm
        (fun x => x.2.1.ne') hci
    · exact HalfDiscs.tendsto_cocompact_of_comp _ hval.norm (fun x => x.2.1.ne') fun _ => rfl
  have hDt : ∀ k, Tendsto (D k) (comap (fun z => ‖z.1.1‖) (𝓝[<] 8)) (cocompact (capPiece k)) := by
    rintro (k | k)
    · refine HalfDiscs.tendsto_cocompact_of_comp (F := fun x => ‖x.1.1‖ / 20) _
        (hval.norm.div_const _) (fun x hx => ?_) fun z => ?_
      · have h : ‖x.1.1‖ < 160 := x.2.2
        linarith
      · rw [hDi]
        ring
    · exact HalfDiscs.tendsto_cocompact_of_comp _ hval.norm (fun x => x.2.2.ne) fun _ => rfl
  have hcD : ∀ k z w, c k z = D k w → ‖w.1.1‖ ≤ collarRadius k z := by
    rintro (k | k) z w h
    · have h1 := h17 z
      have h2 : ‖z.1.1‖ = 20 * ‖w.1.1‖ := (congrArg (fun x => ‖x.1.1‖) h).trans (hDi w)
      linarith [w.2.1]
    · exact (congrArg (fun x => ‖x.1.1‖) h).ge
  have hK : ∀ k, IsCompact (c k '' {z | collarRadius k z < 2} ∪ D k '' {z | 4 < ‖z.1.1‖})ᶜ := by
    rintro (k | k)
    · let K : Set Plane := {x | 0 ≤ x 0} ∩ {x | 2 ≤ ‖x - !₂[9, 0]‖} ∩ Metric.closedBall 0 80
      have hK : IsCompact K := (isCompact_closedBall _ _).inter_left <|
        (isClosed_le continuous_const (by fun_prop)).inter <|
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      have hι : IsInducing fun x : capPiece (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) => x.1.1 :=
        .comp .subtypeVal .subtypeVal
      have hr : Continuous fun z : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) =>
          collarRadius (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) z :=
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
      refine ((hι.isCompact_preimage_iff fun x hx => ?_).2 hK).of_isClosed_subset
        (((((hcc (.inl k)).1.isOpenEmbedding b₀).isOpenMap _ (isOpen_lt hr continuous_const)).union
          (((hDc (.inl k)).1.isOpenEmbedding b₀).isOpenMap _
            (isOpen_lt continuous_const continuous_radius))).isClosed_compl) fun x hx => ?_
      · have h1 : ‖x‖ ≤ 80 := mem_closedBall_zero_iff.1 hx.2
        exact ⟨⟨⟨x, hx.1.1⟩, one_lt_two.trans_le hx.1.2, h1.trans_lt (by norm_num)⟩, rfl⟩
      · refine ⟨⟨x.1.2, (not_lt.1 fun h => hx (.inl ?_) : 2 ≤ ‖x.1.1 - !₂[9, 0]‖)⟩,
          mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (.inr ?_))⟩
        · exact ⟨⟨x.1, x.2.1, h.trans (by norm_num)⟩, h, rfl⟩
        · have h1 : 20 * ‖(dilate.symm x.1).1‖ = ‖x.1.1‖ := by
            rw [← norm_dilate, dilate.apply_symm_apply]
          have h2 : ‖x.1.1‖ < 160 := x.2.2
          have h3 : 4 < ‖(dilate.symm x.1).1‖ := by linarith
          exact ⟨⟨dilate.symm x.1, by linarith, by linarith⟩, h3,
            Subtype.ext (dilate.apply_symm_apply x.1)⟩
    · have h : ((fun z : halfAnnulus => z) '' {z | radius z < 2} ∪
          (fun z => z) '' {z | 4 < radius z})ᶜ = {z | radius z ∈ Icc 2 4} := by
        ext z
        simp
      exact (congrArg IsCompact h).mpr (isCompact_radius_mem_Icc one_lt_two (by norm_num))
  let l : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, (𝓡∂ 2).boundary (capPiece k) → L
    | .inl k, _ => β.1.src (e (.inl k))
    | .inr k, x => if x.1.1.1 1 < 0 then α.src k else α.tgt k
  have hl : ∀ k, IsLocallyConstant (l k) := by
    rintro (k | k)
    · exact IsLocallyConstant.const _
    · exact isLocallyConstant_side _ _
  have hlD : ∀ k z (x : (𝓡∂ 2).boundary (capPiece k)), x.1 = D k z →
      l k x = if z.1.1 1 < 0 then β.1.src (e k) else β.1.tgt (e k) := by
    rintro (k | k) z ⟨_, hx⟩ rfl
    · rw [← hc k, ite_self]
    · rw [hs, ht]
  let e' : Fin β.1.numClosed ⊕ Fin β.1.numOpen ≃ Fin α.numClosed ⊕ Fin α.numOpen :=
    (Equiv.emptySum _ _).trans e.symm
  have hbd : ((𝓡∂ 2).boundary halfAnnulus).Nonempty := by
    have h : ‖(!₂[0, 3] : Plane)‖ = 3 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    exact ⟨⟨⟨!₂[0, 3], le_rfl⟩, by rw [h]; norm_num, by rw [h]; norm_num⟩,
      mem_boundary_halfAnnulus.2 rfl⟩
  obtain ⟨A, a, ha, hinj, hsurj, hJ, hin, hout⟩ := exists_of_pieces (n := 0) e' (U := capPiece)
    (fun _ => hbd) (I := fun k _ _ => planeI)
    (fun k => isComplexFamily_planeI 0 (M := capPiece k) fun _ _ => rfl) (c := fun k _ => c k)
    (d := fun
      | .inl m => isEmptyElim m
      | .inr m => fun _ z => D (e' (.inr m)) z) hcc
    ((OpenClosedFamily.forall_boundary β).2 fun m => hDc _) (fun k _ => hct k)
    ((OpenClosedFamily.forall_boundary β).2 fun m _ => hDt _)
    ((OpenClosedFamily.forall_boundary β).2 fun m _ => hcD _)
    ((OpenClosedFamily.forall_boundary β).2 fun m _ => hK _) hl
    (by rintro k b z ⟨_, hx⟩ rfl; rfl)
    fun m b z x hx => (hlD (e.symm m) z x hx).trans (by rw [e.apply_symm_apply])
  have hout' : ∀ k b z, A.outgoing (.inr (e k)) b z = a k (D k z) := fun k b z => by
    refine (hout (.inr (e k)) b z).trans ?_
    show a (e.symm (e k)) (D (e.symm (e k)) z) = a k (D k z)
    rw [e.symm_apply_apply]
  classical
  let q : ∀ k : Fin α.numClosed, EuclideanHalfSpace 2 →
      capPiece (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) := fun k x =>
    if h : x ∈ annulus 1 then ⟨x, h⟩ else c (.inl k) (nonempty_collar k).some
  have hq : ∀ k x (hx : x ∈ annulus 1), q k x = ⟨x, hx⟩ := fun k x hx => dif_pos hx
  let g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier := fun k x => a (.inl k) (q k x)
  have hg : ∀ k, g k ∘ Subtype.val = a (.inl k) := fun k => funext fun x =>
    congrArg (a (.inl k)) (hq k x.1 x.2)
  have hloc : ∀ k, ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (g k) x := fun k x hx =>
    isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val
      (capPiece (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)) ⟨x, hx⟩)
      (by rw [hg k]; exact ha (.inl k) ⟨x, hx⟩)
  have hd : ∀ k (x : capPiece (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)) (v : Plane),
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (a (.inl k)) x v : Plane) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x.1 v :=
    fun k x v => by
      rw [← hg k, mfderiv_comp x ((hloc k x.1 x.2).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x), mfderiv_opens_subtype_val]
      rfl
  refine ⟨A, g, hloc, fun b k x hx v => ?_, fun k k' x hx x' hx' h => ?_, fun k x hx k' b z h => ?_,
    fun b p => ?_, fun k b z => ?_, fun k b z => ?_, fun k b z => ?_⟩
  · exact (hd k ⟨x, hx⟩ (planeI v)).symm.trans ((hJ (.inl k) b ⟨x, hx⟩ v).trans
      (congrArg₂ (fun (p : A.carrier) (w : Plane) => (A.J b p w : Plane))
        (congrFun (hg k) ⟨x, hx⟩).symm (hd k ⟨x, hx⟩ v)))
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj (hinj _ _ _ _ h)
    obtain rfl := Sum.inl_injective h1
    have h2 := eq_of_heq h2
    rw [hq k x hx, hq k x' hx'] at h2
    exact ⟨rfl, congrArg Subtype.val h2⟩
  · exact Sum.inl_ne_inr (Sigma.mk.inj (hinj _ _ _ _ (h.trans (hin _ b z)))).1
  · obtain ⟨k | k, x, rfl⟩ := hsurj p
    · exact .inl ⟨k, x.1, x.2, congrFun (hg k) x⟩
    · exact .inr ⟨k, x, hin (.inr k) b x⟩
  · exact (hin _ b z).trans (congrFun (hg k) (c _ z)).symm
  · exact (hout' _ b z).trans (congrFun (hg k) (D _ z)).symm
  · exact (hout' (.inr k) b z).trans (hin (.inr k) b z).symm

end FurtherNotions.CircleCapping

end
