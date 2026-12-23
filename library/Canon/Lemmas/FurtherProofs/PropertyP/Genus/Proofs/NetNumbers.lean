/-
The law for necks of genus two which are joined in another way holds for the numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.EmptyPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.EvenPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetForm
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.JoinedCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Letters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRests
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NetCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedRests
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RestComponents
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# Numbers of spaces whose necks are joined in another way

Two twisted spaces have a common part which is bounded by necks of genus two.  The necks are taken
out of both spaces.  The rest of the second space is the common part, and the rest of the first one
is its disjoint union with another half.  Data in general position on the parts and on the necks
give the numbers of both spaces, so they are those of one family of signs.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.hasNetCount_of_isJoin`
* `FurtherProofs.PropertyP.hasNetSigns_number`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold TopologicalSpace
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁}
  {K : SurfaceNeck} {Φ : ℝ × N → K.piece} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {I J Θ : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype Θ] {X Y : TwistedSpace}
  {e : J → K.piece → X.toPiece} {π : I × Bool → J} {θ : J → Θ} {c : I → K.piece → Y.toPiece}
  {V : Opens X.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
  {ι : X.toPiece.restrict V hV → Y.toPiece} {τ : K.piece → ℝ}
  {A : Θ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Θ → N → ℍ[ℝ]}
  {l₀ l₁ : List (Place X.toPiece)} {l : List (Place (X.toPiece.restrict V hV))}
  {l₂ : List (Place Y.toPiece)}

/-- **The numbers of two spaces with a common part** for necks of genus two, in the coordinates of a
product. -/
theorem SurfaceNeck.IsCylinder.hasNetCount_of_isJoin (hK : K.IsCylinder Φ f.toFun)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) (hτ : ∀ p, τ (Φ p) = p.1)
    (h : Piece.IsJoin τ e π c ι) (hπ : Surjective π) (hX : X.IsConnected) (hY : Y.IsConnected)
    (hD : ∀ D, Piece.IsSide {x | ∀ j y, τ y = 0 → e j y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < X.time x)
    (hι : ∃ C, IsCompact C ∧ ∀ x : V, ι x ∉ C → Piece.IsRotationAt ι x)
    (hθ : ∀ i, θ (π (i, false)) = θ (π (i, true)))
    (hA : ∀ t i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A t y i k)
    (hA' : ∀ t y, A t y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ t (g : Fin 2 → ℤˣ) y, A t (g • y) = A t y)
    (hb : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b t)) (hb' : ∀ t y, b t y * b t y = -1)
    (hbg : ∀ t (g : Fin 2 → ℤˣ) y, b t (g • y) = b t y)
    (hΦA : ∀ j ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄,
      IsProductPart (Fin 2 → ℤˣ) f.toFun R.frame univ τ (A (θ j)) k →
        Piece.IsPart (fun x => e j (Φ (k.symm x))) ∧
        Piece.CarriesField (fun x => e j (Φ (k.symm x))) (fun x => b (θ j) (k.symm x).2)
          X.complexField)
    (hl : IsSeparated (l₀ ++ l₁)) (hl₀ : ∀ p ∈ l₀, Disjoint p.zeros V)
    (hl₀' : ∀ p ∈ l₀, p.zeros ≠ ∅) (hle : ∀ p ∈ l₀ ++ l₁, p.IsInRest e)
    (hl₁ : List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece))
      l l₁) (hl₂ : List.Forall₂ (Place.IsImage ι) l l₂) :
    HasNetCount π (fun n => number X (K.allPlaces h.isPart_old n ++ (l₀ ++ l₁))) fun n =>
      number Y (K.allPlaces h.isPart_new n ++ l₂) := by
  classical
  -- the neck
  have ht := hN.isTwist
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  obtain ⟨μ, hμ, hδ⟩ := exists_forall_injective_sign ht
  obtain ⟨T', hT', hT⟩ := hN.exists_hasSignLevels ht zero_mem_symmOps
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  have hS : IsOpen (lowStrip (Fin 2 → ℤˣ) low) := isOpen_lowStrip hN.isSheet_low fun g =>
    (ht.contMDiff_smul g).continuous
  have hS' : (lowStrip (Fin 2 → ℤˣ) low).Nonempty :=
    ⟨low (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩
  have hSG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ lowStrip (Fin 2 → ℤˣ) low,
      g • y ∈ lowStrip (Fin 2 → ℤˣ) low := fun g y hy => smul_mem_lowStrip g hy
  obtain ⟨α, _, o, E, _, _, g, u, L, M, m, p, p', ε, ε', hu, hL, hX', hY', ho, ha, hs⟩ :=
    h.exists_isRest hK.isCylinderMap hK.surjective hK.exists_matrix hτ hX hY hD hι (by simp)
      f.isFrame ht (A := fun j => A (θ j)) (b := fun j => b (θ j)) (fun j => hA _) (fun j => hA' _)
      (fun j => hAg _) (fun j => hb _) (fun j => hb' _) (fun j => hbg _)
      (fun i => congrArg A (hθ i)) (fun i => congrArg b (hθ i)) hΦA
  let _ := Fintype.ofFinite α
  let _ := fun a => Fintype.ofFinite (E a)
  have : Nonempty J := ⟨π (Classical.arbitrary _)⟩
  have : ∀ {S : Type} [Nonempty S], Nonempty (Sheets S N) := fun {S _} =>
    ⟨Sheets.mk (Classical.arbitrary _) (Classical.arbitrary N)⟩
  -- the other surfaces
  let Ψ' : ℝ × Sheets J N → X.toPiece := fun q => e (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))
  have hΨ' : ∀ {D : Set X.toPiece}, (∀ j, Disjoint D (range (e j))) → Disjoint D (range Ψ') :=
    fun {D} hD => disjoint_right.2 fun _ ⟨q, hq⟩ hx =>
      disjoint_left.1 (hD (Sheets.index q.2)) hx ⟨_, hq⟩
  obtain ⟨n, k, k', hn, hnk, hk', hlk', hk₀⟩ := hX'.exists_places_sum hL h.isPart
    (fun x hx => ho x (hx.trans (by norm_num)))
    (fun a h x hx => ha a h x (hx.trans (by norm_num))) hs hl₀
    (fun q hq => hΨ' ((hle q hq).disjoint h.isPart_old)) hl₁ hl₂
  obtain ⟨k₀, hk₀, hlk₀⟩ := hk₀.resolve_left fun ⟨q, hq, h0⟩ => hl₀' q hq h0
  obtain ⟨n', i, hi⟩ := Piece.exists_sigma_places hL.isEmbedding n
  obtain ⟨k₁, hk₁, hk₁'⟩ := Place.exists_forall₂_of_sigma hi hnk
  obtain ⟨l₃, hl₃, hl₃'⟩ := List.perm_comp_forall₂ (Multiset.coe_eq_coe.1 (hk₁'.trans hk₀.symm))
    hlk₀.flip
  have hmem : ∀ {S S' : Type} {R : S → S' → Prop} {l : List S} {l' : List S'},
      List.Forall₂ R l l' → ∀ q ∈ l, ∃ r ∈ l', R q r := fun {S S' R l l'} h => by
    induction h with
    | nil => exact fun q hq => (List.not_mem_nil hq).elim
    | cons h1 _ ih => exact List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, h1⟩, fun q hq =>
        (ih q hq).imp fun r hr => ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩⟩
  have hl₃s : IsSeparated l₃ := (hl₃'.pairwise_iff fun h => h.symm).2 hl
  have hk₁s : IsSeparated k₁ := by
    have h1 : k₁.map Place.zeros = l₃.map Place.zeros := by
      rw [← List.forall₂_eq_eq_eq]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (hl₃.imp fun _ _ h => h.1.symm))
    exact List.pairwise_map.1 (h1 ▸ List.pairwise_map.2 hl₃s)
  have hka : ∀ a, (k a).Subperm k₁ := fun a => Multiset.coe_le.1 (hk₁' ▸
    Finset.single_le_sum (f := fun a => (k a : Multiset (Place X.toPiece)))
      (fun _ _ => zero_le) (Finset.mem_univ a))
  have hns : ∀ a, IsSeparated (n a) := fun a => by
    obtain ⟨k₂, h1, h2⟩ := hka a
    exact (IsSeparated.of_injOn (hX'.isPartOn_part hL a).injOn
      (fun q hq x hx => hn a q hq hx.1) (hnk a)).2
        ((h1.pairwise_iff fun h => h.symm).1 (hk₁s.sublist h2))
  have hneck := hL.exists_neck_mem (hX'.exists_neck_mem hX)
  have hG : ∀ a (g : Fin 2 → ℤˣ) (x : (M a).toPiece), g • x ∈ connectedComponent x := fun a =>
    TwistedHalf.smul_mem_connectedComponent (hneck a) fun g y =>
      (Sheets.isOpenEmbedding_mk (Sheets.index y)).continuous.mapsTo_connectedComponent
        (Sheets.proj y) (PreconnectedSpace.connectedComponent_eq_univ (Sheets.proj y) ▸
          mem_univ (g • Sheets.proj y))
  have hnc : ∀ a, ∀ q ∈ n a, q.region ⊆ {x | (M a).neckTime x < 1 / 2} ∧
      ∃ z, q.zeros ⊆ connectedComponent z := fun a q hq => by
    refine ⟨hn a q hq, ?_⟩
    obtain ⟨r, hr, hqr⟩ := hmem (hnk a) q hq
    obtain ⟨r', hr', hrr, -⟩ := hmem hl₃ r ((hka a).subset hr)
    obtain ⟨D, hD, hDe, hDr⟩ := hle r' (hl₃'.subset hr')
    exact hX'.exists_zeros_subset_connectedComponent hL (hG a) hD (hΨ' hDe) hqr (hn a q hq)
      (hrr ▸ hDr)
  -- the pieces of nets
  have hg : Bijective fun e : Σ a, E a => g e.1 e.2 := by
    obtain ⟨h1, h2⟩ := hL.bijective_slices
    let y := Classical.arbitrary N
    refine ⟨fun ⟨a, e⟩ ⟨a', e'⟩ he => ?_, fun j => ?_⟩
    · have h3 := h1 (a₁ := ⟨a, Sheets.mk e y⟩) (a₂ := ⟨a', Sheets.mk e' y⟩)
        (congrArg (fun j => Sheets.mk j y) he)
      obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
      exact congrArg _ (congrArg Sheets.index (eq_of_heq h4))
    · obtain ⟨⟨a, z⟩, hz⟩ := h2 (Sheets.mk j y)
      exact ⟨⟨a, Sheets.index z⟩, congrArg Sheets.index hz⟩
  let ν : (Σ a, E a) ≃ J × ℤˣ := Equiv.ofBijective _ hg
  borelize (Sheets (J × ℤˣ) N)
  borelize (L.toPiece : Type)
  let _ : ∀ a, MeasurableSpace (M a).toPiece := fun a => borel _
  have _ : ∀ a, BorelSpace (M a).toPiece := fun a => ⟨rfl⟩
  let _ : ∀ a, MeasurableSpace (Sheets (E a) N) := fun a => borel _
  have _ : ∀ a, BorelSpace (Sheets (E a) N) := fun a => ⟨rfl⟩
  replace hδ := hδ μ ⟨hμ, le_rfl⟩
  have hfL : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (sheetsFrame (Prod.snd : J × ℤˣ → ℤˣ) f.toFun) univ := isLocalFrameOn_sheetsFrame f.isFrame
  have hfM : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (sheetsFrame (fun e => (g a e).2) f.toFun) univ := fun a => isLocalFrameOn_sheetsFrame f.isFrame
  obtain ⟨n₁, h1⟩ := TwistedHalf.IsSum.exists_forall_isRegular (ν := ν) (σ := Prod.snd)
    (T := fun _ => T' 1) hL hfM hfL (fun _ => (hT 1).1) zero_mem_symmOps hδ hΨ hS hSG hneck hns hnc
    hi
  obtain ⟨n₂, h2⟩ := hK.isMiddleSurface.exists_letters (Y := Θ) (A := A) (c := b)
    (T := fun _ _ => T' 1) hA hA' hAg hb hb' hbg (fun _ _ => (hT 1).2) (fun _ _ => (hT 1).1)
    zero_mem_symmOps hδ hΨ hS hS' hSG
  obtain ⟨r₁, h1⟩ := h1 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨r₂, h2⟩ := h2 (max n₁ n₂) (le_max_right _ _)
  obtain ⟨Q, C, Z, _, q, z, ξ, w, Q', C', q', z', ξ', w', h3, h4, h5, h6⟩ :=
    h1 (max r₁ r₂) (le_max_left _ _)
  obtain ⟨x, h2⟩ := h2 (max r₁ r₂) (le_max_right _ _)
  choose t σ ht' htr hσ using fun k => NetPiece.exists_isTube (ϑ := Fin (max n₁ n₂)) (hA k) (hA' k)
    (hAg k) (hb k) (hb' k) (hbg k) (hT 1).2 (hT 1).1 zero_mem_symmOps hδ hS hS' hSG (max r₁ r₂)
  have hn' : ∀ r ∈ n', r.region ⊆ {x | L.neckTime x < 1 / 2} := fun r hr => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    obtain ⟨⟨a, j⟩, rfl⟩ := i.surjective j
    rw [(hi a j).region_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (hL.neckTime_eq a x).trans_lt (hn a _ (List.get_mem _ j) hx)
  have hO : (L.netPiece hfL Sheets.mk Q' C' q' z' ξ' w').IsRest f.toFun (fun j => A (θ j))
      (fun j => b (θ j)) (Equiv.refl _) Φ e p ε :=
    hX'.netPiece_sheets (η := Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) hX h.isPart_old h.disjoint_old hfL hn'
  have hue : ∀ l, (g o l).1 = π (u.symm l) ∧ (g o l).2 = tubeEnd.symm (u.symm l).2 := fun l => by
    have h7 := hu (u.symm l)
    rw [u.apply_symm_apply] at h7
    exact Prod.ext_iff.1 h7
  have hθo : ∀ l, θ (g o l).1 = θ (π ((u.symm l).1, false)) := fun l => by
    rw [(hue l).1]
    obtain ⟨i, s⟩ := u.symm l
    cases s
    exacts [rfl, (hθ i).symm]
  let η : E o ≃ I × ℤˣ :=
    { toFun := fun l => ((u.symm l).1, (g o l).2)
      invFun := fun k => u (k.1, tubeEnd k.2)
      left_inv := fun l => by
        beta_reduce
        rw [(hue l).2, tubeEnd.apply_symm_apply]
        exact u.apply_symm_apply l
      right_inv := fun k => by
        beta_reduce
        rw [hu, u.symm_apply_apply, tubeEnd.symm_apply_apply] }
  have hη : η = u.symm.trans ((Equiv.refl I).prodCongr tubeEnd.symm) :=
    Equiv.ext fun l => Prod.ext rfl (hue l).2
  have hP : ((M o).netPiece (hfM o) Sheets.mk (Q o) (C o) (q o) (z o) (ξ o) (w o)).IsRest f.toFun
      (fun i => A (θ (π (i, false)))) (fun i => b (θ (π (i, false))))
      (u.symm.trans ((Equiv.refl I).prodCongr tubeEnd.symm)) Φ c p' ε' :=
    hη ▸ hY'.netPiece_sheets (η := η)
      (fun l y => congrArg (fun l => Sheets.mk l y) (η.symm_apply_apply l)) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun l y => congrArg (fun t => (((g o l).2 : ℤ) : ℝ) • A t y) (hθo l))
      (fun l y => congrArg (fun t => b t y) (hθo l)) hY h.isPart_new h.disjoint_new (hfM o) (hn o)
  obtain ⟨hl₂s, hl₂c⟩ := h.isSeparated (List.pairwise_append.1 hl).2.1
    (fun q hq => (hle q (List.mem_append_right _ hq)).disjoint h.isPart_old) hl₁ hl₂
  have hx : ∀ k, (x k).IsRegular (max r₁ r₂) (fun s => -s) (fun _ => T' 1)
      (lowStrip (Fin 2 → ℤˣ) low) (∑ s, SliceTerm.signFlow ht 0 μ (-s) - (x k).half.degree μ) :=
    fun k => (h2 k).2.2 ▸ (h2 k).2.1
  have hx' : ∀ k v, (x k).point v 1 1 = (x k).point v 1 0 ∧
      (x k).point v (-1) = nextSigns 1 1 ((x k).point v 1) := fun k v => by
    obtain ⟨τ, j, hj, hl⟩ := (h2 k).1.exists_isTube
    exact hT'.eq_nextSigns (σ := fun _ => 1) (h2 k).1.hasEnds hj.card_eq hl.length_eq.symm
      (h2 k).2.1 v
  have key := hK.hasNetCount (θ := θ) (s := Equiv.refl _) (P := fun a => (M a).netPiece (hfM a)
    Sheets.mk (Q a) (C a) (q a) (z a) (ξ a) (w a)) hO hP (fun k => (h2 k).1) ht' hδ
    (SliceTerm.signFlow ht 0 μ) (hT 1).1.isLoopSum h4 h3 hx htr σ hσ hx'
    (fun a => ⟨isFrameEmbedding_sheetsFrame, ⟨fun _ _ h => Prod.ext (congrArg Sheets.index h)
      (congrArg Sheets.proj h), fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩, fun _ _ => rfl,
        fun _ _ => rfl⟩) hg (fun v => ⟨_, _, _, h6 v, fun _ _ _ => rfl⟩) h5 hu hθ hπ hk₁ hl₃.flip
    hl₃s (fun q hq => (hle q (hl₃'.subset hq)).disjoint h.isPart_old) hk' hlk' hl₂s hl₂c
  simpa only [number_perm (hl₃'.append_left _)] using key

/-- **The law for necks of genus two which are joined in another way** holds for the numbers of
solutions. -/
theorem hasNetSigns_number : HasNetSigns number := by
  intro K I J Θ _ _ _ _ X Y e π θ c V hV ι h l₀ l₁ l l₂ hK hR hπ hX hY hD hι hθ hF hl hl₀ hle hl₁
    hl₂
  obtain ⟨R, hR0, hR⟩ := hR
  -- the neck as a product
  obtain ⟨o⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨α, n, u, hα⟩ := isDoubleTorus_sewnTori.exists_isFramedDoubleTorus
  obtain ⟨Φ, hΦ, -⟩ := K.exists_isCylinder o isOfType_sewnTori hα hK
  obtain ⟨d, d', up, low, hN, -⟩ := hα.exists_isFramedNeck 0
  borelize (circleProductRoots α 0).Cover
  obtain ⟨o₁, f, hf⟩ := exists_orientedFrame (RootData.isLocalFrameOn_liftFrame
    (a := circleProductRoots α 0) (isLocalFrameOn_circleProductFrame hα.isStableFrame))
  rw [← hf] at hΦ hN
  obtain ⟨τ, s, hτ, hτ0, hJ⟩ := hΦ.exists_isJoin h
  choose F hF hFt w hw using hF
  choose A b hA hA' hAg hb hb' hbg hAb using fun t => hΦ.exists_turn f.isFrame hN.isTwist (hF t)
    (hFt t) (J := {j // θ j = t}) (e := fun j => e j) (fun j => h.isPart_old j) fun j => hw t j j.2
  have hπ' : Surjective fun k : I × Bool => π (k.1, s k.2) :=
    hπ.comp ((Equiv.refl I).prodCongr s).surjective
  have hθ' : ∀ i b, θ (π (i, b)) = θ (π (i, false)) := fun i b => by
    cases b
    exacts [rfl, (hθ i).symm]
  have key : ∀ {l₀ : List (Place X.toPiece)}, IsSeparated (l₀ ++ l₁) →
      (∀ p ∈ l₀, Disjoint p.zeros V) → (∀ p ∈ l₀, p.zeros ≠ ∅) → (∀ p ∈ l₀ ++ l₁, p.IsInRest e) →
      HasNetCount (fun k => π (k.1, s k.2)) (fun n => number X (K.allPlaces h.isPart_old n ++
        (l₀ ++ l₁))) fun n => number Y (K.allPlaces h.isPart_new n ++ l₂) :=
    fun hl hl₀ hl₀' hle => hΦ.hasNetCount_of_isJoin hN hτ hJ hπ' hX hY
      (by simpa only [hτ0] using hD) hι (fun i => (hθ' _ _).trans (hθ' _ _).symm) hA hA' hAg hb hb'
      hbg (fun j R τ k hk => hAb (θ j) ⟨j, rfl⟩ hk) hl hl₀ hl₀' hle hl₁ hl₂
  have hc : HasNetCount (fun k => π (k.1, s k.2)) (fun n => number X (K.allPlaces h.isPart_old n ++
      (l₀ ++ l₁))) fun n => number Y (K.allPlaces h.isPart_new n ++ l₂) := by
    by_cases h0 : ∃ q ∈ l₀, q.zeros = ∅
    · obtain ⟨q, hq, h0⟩ := h0
      have h1 := (key (l₀ := []) (List.pairwise_append.1 hl).2.1 (by simp) (by simp) fun p hp =>
        hle p (List.mem_append_right _ hp)).zero
      have h2 : ∀ n, number X (K.allPlaces h.isPart_old n ++ (l₀ ++ l₁)) = 0 := fun n => by
        obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_append_right
          (K.allPlaces h.isPart_old n) (List.mem_append_left l₁ hq))
        have h2 := SurfaceNeck.isSeparated_allPlaces h.isPart_old h.disjoint_old hl
          (fun p hp => (hle p hp).disjoint h.isPart_old) n
        rw [hst] at h2 ⊢
        rw [number_perm List.perm_middle]
        exact isInvariant_number.number_eq_zero hX h0 (List.pairwise_cons.1
          ((List.perm_middle.pairwise_iff fun h => h.symm).1 h2)).2
      simp only [h2]
      exact h1
    · push Not at h0
      exact key hl hl₀ (fun q hq => (h0 q hq).ne_empty) hle
  replace hle := fun p hp => (hle p hp).disjoint h.isPart_old
  obtain ⟨hl₂s, hl₂c⟩ := h.isSeparated (List.pairwise_append.1 hl).2.1
    (fun q hq => hle q (List.mem_append_right _ hq)) hl₁ hl₂
  obtain ⟨A, B, hA, hB, S, p, q, hp, hq, h1, h2⟩ := hc.exists_netSigns hπ
    (fun h1 _ => hR.number_eq_zero hR0 isInvariant_number hX h.isPart_old h.disjoint_old hl hle h1)
    fun h1 _ => hR.number_eq_zero hR0 isInvariant_number hY h.isPart_new h.disjoint_new hl₂s hl₂c h1
  exact ⟨A, B, Unit, hA, hB, inferInstance, S, p, q, 1, hp, hq, one_ne_zero, fun m => by
    rw [one_pow, mul_one]
    exact h1 m, fun m => by
    rw [one_pow, mul_one]
    exact h2 m⟩

end FurtherProofs.PropertyP
