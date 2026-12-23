/-
Slabs of surfaces between two links.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Track

/-!
# Slabs

A surface in the product of the line with a closed 3-manifold is cut at two times near which it
stands still.  The slab between them is a bordism, if the surface has no closed components there.  A
change of the time gives an isomorphic bordism.

## Main definition

* `FurtherProofs.Orbifold.ConeStructure.IsJoined E s s'`: each point is joined with an end.

## Main results

* `FurtherProofs.Orbifold.Ground.LinkSlice.exists_isSurface`: slabs are bordisms.
* `FurtherProofs.Orbifold.Ground.IsTrack.exists_isIsomorphism`: changes of the time.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType
open SingularCube (IsSurface)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {𝒮 : Type*} [SliceType 𝒮]
  {K K' : G.LinkSlice 𝒮} {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- In the slab between the times `s` and `s'` each point of the surface is joined with an end in
the surface, and each other point off the surface. -/
def ConeStructure.IsJoined (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (s s' : ℝ) : Prop :=
  ∀ x : ℝ × Y, x.1 ∈ Ioo s s' → ∃ A ⊆ (Ioo s s' ×ˢ univ : Set (ℝ × Y)), IsPreconnected A ∧ x ∈ A ∧
    (∀ y ∈ A, y ∈ E.zeros ↔ x ∈ E.zeros) ∧
      ((A ∩ {p | p.1 < s + 1 / 2}).Nonempty ∨ (A ∩ {p | s' - 1 / 2 < p.1}).Nonempty)

namespace Ground

/-- **Slabs between two links** are bordisms.  Each point is joined with an end. -/
theorem LinkSlice.exists_isSurface [Nonempty Y] (h𝒮 : indexStep 𝒮 ∣ 4)
    (hE : univ ×ˢ closure G.region ⊆ G.link.stillSet E) {s s' : ℝ} (hs : s + 1 < s')
    (hK : Icc (s - 1 / 2) (s + 1 / 2) ×ˢ univ ⊆ K.link.stillSet E)
    (hK' : Icc (s' - 1 / 2) (s' + 1 / 2) ×ˢ univ ⊆ K'.link.stillSet E)
    (h : E.IsJoined s s') :
    ∃ X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice,
      X.IsSurface G (Ioo s s' ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E s one_half_pos)
        fun _ => K'.neck E s' one_half_pos := by
  have h1 := K.isGraphNeck_neck E s one_half_pos
  have h2 := K'.isGraphNeck_neck E s' one_half_pos
  have h3 : Disjoint (closure (K.neck E s one_half_pos).target)
      (closure (K'.neck E s' one_half_pos).target) :=
    disjoint_left.2 fun p hp hp' => by
      linarith [(K.closure_target_neck E s one_half_pos hp).1.2,
        (K'.closure_target_neck E s' one_half_pos hp').1.1]
  have h4 : between (M := ConeManifold E) (Homeomorph.refl (ℝ × Y)) (fun _ => s) (fun _ => s') =
      (Ioo s s' ×ˢ univ : Set (ℝ × Y)) := ext fun p => (and_iff_left trivial).symm
  have h5 := (congrArg (fun U => IsRegion U _ _) h4).mp (isRegion_between
    (q := (Homeomorph.refl (ℝ × Y) : ConeManifold E ≃ₜ ℝ × Y)) continuous_const continuous_const
    one_half_pos one_half_pos h1 h2 fun _ => by linarith)
  refine Ground.exists_isSurface h𝒮 hE (fun _ => LinkSlice.isNeck one_half_pos hK)
    (fun _ => LinkSlice.isNeck one_half_pos hK') ?_ h5 ?_ fun x hx => ?_
  · rintro (i | i) (k | k) hik
    exacts [absurd rfl hik, h3, h3.symm, absurd rfl hik]
  · obtain ⟨y⟩ : Nonempty Y := inferInstance
    exact ⟨(s + 1 / 2, y), ⟨by linarith, by linarith⟩, trivial⟩
  · obtain ⟨A, hA, hAc, hxA, hAE, h6⟩ := h x hx.1
    refine ⟨A, hA, hAc, hxA, fun y hy => ?_, h6.imp ?_ ?_⟩
    · rw [ConeManifold.singularSet_eq]
      exact hAE y hy
    · rintro ⟨y, hy, hy'⟩
      exact ⟨(), y, hy, (h1.mem_target_earlyEnd one_half_pos).2 ⟨(hA hy).1.1, hy'⟩⟩
    · rintro ⟨y, hy, hy'⟩
      exact ⟨(), y, hy, (h2.mem_target_lateEnd one_half_pos).2 ⟨hy', (hA hy).1.2⟩⟩

/-- **Surfaces without closed components.** -/
theorem IsTrack.isJoined [ConnectedSpace Y] {a b : ℝ} {C C' : ConeStructure (𝓡 3) Y}
    (hE : G.IsTrack E a b C C') {O L₀ L L' : Set Y} {D : Set (ℝ × Y)}
    (hD : IsSurface O L₀ D a b L L') (hED : ∀ p, p.1 ∈ Icc a b → (p ∈ E.zeros ↔ p ∈ D)) :
    E.IsJoined (a - 1) (b + 1) := fun x hx => by
  have h1 (U : Set (ℝ × Y)) (hU : U ⊆ Icc a b ×ˢ univ) : E.zeros ∩ U = D ∩ U :=
    ext fun p => and_congr_left fun hp => hED p (hU hp).1
  refine SingularCube.exists_isPreconnected_of_isClosed E.isSubmanifoldAt (sub_one_lt a) hD.lt
    (lt_add_one b) (L := C.zeros) (L' := C'.zeros)
    (fun p hp => ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.early ⟨hp, trivial⟩))
    (fun p hp => ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.late ⟨hp, trivial⟩)) ?_ hx
    one_half_pos
  rw [h1 _ subset_rfl, h1 _ (prod_mono Ioo_subset_Icc_self subset_rfl)]
  exact fun A hA => hD.eq_empty hA

end Ground

section Time

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Changes of the time are local diffeomorphisms. -/
theorem isLocalDiffeomorph_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (θ p.1, p.2) := by
  refine IsLocalDiffeomorph.prodMap (f := θ) (g := id) (fun t => ?_)
    (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph
  have h1 (v : ℝ) : fderiv ℝ θ t v = v * deriv θ t := fderiv_eq_smul_deriv v
  have h2 : Bijective (fderiv ℝ θ t) :=
    ⟨fun v w h => mul_right_cancel₀ (hθ' t).ne' ((h1 v).symm.trans (h.trans (h1 w))),
      fun w => ⟨w / deriv θ t, (h1 _).trans (div_mul_cancel₀ w (hθ' t).ne')⟩⟩
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' t) (.of_forall fun t => hθ.contMDiff t) ?_
  rwa [mfderiv_eq_fderiv]

variable [ConnectedSpace Y] {E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {X X' : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice} {a b t t' : ℝ}

/-- **Changes of the time** give isomorphic bordisms. -/
theorem Ground.IsTrack.exists_isIsomorphism (h𝒮 : indexStep 𝒮 ∣ 4)
    (hE : G.IsTrack E a b K.link K'.link) (hEJ : E.IsJoined (a - 1) (b + 1))
    (hE' : univ ×ˢ closure G.region ⊆ G.link.stillSet E')
    (hX : X.IsSurface G (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y))
      (fun _ => K.neck E (a - 1) one_half_pos) fun _ => K'.neck E (b + 1) one_half_pos)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t) (htt' : t + 1 < t')
    (h1 : ∀ r, |r - (a - 1)| ≤ 1 / 2 → θ r = t + (r - (a - 1)))
    (h2 : ∀ r, |r - (b + 1)| ≤ 1 / 2 → θ r = t' + (r - (b + 1)))
    (h0 : ∀ p : ℝ × Y, p ∈ E.zeros ↔ (θ p.1, p.2) ∈ E'.zeros)
    (hs : ∀ p : ℝ × Y, p.1 < a → (θ p.1, p.2) ∈ K.link.stillSet E')
    (hs' : ∀ p : ℝ × Y, b < p.1 → (θ p.1, p.2) ∈ K'.link.stillSet E') :
    ∃ X' : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice, X'.IsSurface G
      (Ioo t t' ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E' t one_half_pos)
        (fun _ => K'.neck E' t' one_half_pos) ∧ ∃ i V, X.IsIsomorphism X' i V := by
  have hm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have h3 : θ (a - 1) = t := by rw [h1 _ (by norm_num), sub_self, add_zero]
  have h4 : θ (b + 1) = t' := by rw [h2 _ (by norm_num), sub_self, add_zero]
  have h5 (s r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) : |s + 1 / 2 * r - s| ≤ 1 / 2 := by
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [hr.1, hr.2]
  have h6 {s : ℝ} (h : s ∈ Ioo t t') : ∃ r ∈ Ioo (a - 1) (b + 1), θ r = s := by
    rw [← h3, ← h4] at h
    exact intermediate_value_Ioo (hm.lt_iff_lt.1 (h.1.trans h.2)).le hθ.continuous.continuousOn h
  obtain ⟨X', hX'⟩ := LinkSlice.exists_isSurface (K := K) (K' := K') h𝒮 hE' htt' (fun p hp => by
    have h7 := h1 (p.1 - t + (a - 1)) (by
      rw [add_sub_cancel_right, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2])
    have h8 := hs (p.1 - t + (a - 1), p.2) (by
      show p.1 - t + (a - 1) < a
      linarith [hp.1.2])
    rwa [h7, add_sub_cancel_right, add_sub_cancel] at h8) (fun p hp => by
    have h7 := h2 (p.1 - t' + (b + 1)) (by
      rw [add_sub_cancel_right, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2])
    have h8 := hs' (p.1 - t' + (b + 1), p.2) (by
      show b < p.1 - t' + (b + 1)
      linarith [hp.1.1])
    rwa [h7, add_sub_cancel_right, add_sub_cancel] at h8) fun x hx => by
    obtain ⟨r, hr, hrx⟩ := h6 hx
    obtain ⟨A, hA, hAc, hxA, hAE, h7⟩ := hEJ (r, x.2) hr
    have hx' : (θ r, x.2) = x := Prod.ext hrx rfl
    refine ⟨(fun p : ℝ × Y => (θ p.1, p.2)) '' A, ?_, hAc.image _
      ((hθ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn,
      ⟨_, hxA, hx'⟩, ?_, h7.imp ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨h3 ▸ hm (hA hp).1.1, h4 ▸ hm (hA hp).1.2⟩, trivial⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [← h0, hAE p hp, h0]
      exact (congrArg (· ∈ E'.zeros) hx').to_iff
    · rintro ⟨p, hp, hp'⟩
      refine ⟨_, ⟨p, hp, rfl⟩, (hm hp').trans_eq ?_⟩
      rw [h1 _ (by rw [add_sub_cancel_left, abs_of_pos one_half_pos]), add_sub_cancel_left]
    · rintro ⟨p, hp, hp'⟩
      refine ⟨_, ⟨p, hp, rfl⟩, lt_of_eq_of_lt ?_ (hm hp')⟩
      rw [h2 _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos one_half_pos]), sub_sub_cancel_left,
        sub_eq_add_neg]
  refine ⟨X', hX', ?_⟩
  refine hX.exists_isIsomorphism_of_zeros hX' (isLocalDiffeomorph_time hθ hθ')
    (fun p q h => Prod.ext (hm.injective congr($h.1)) congr($h.2)) h0 ?_ (fun _ => id)
    (a := a - 1 / 4) (b := b + 1 / 4) (by linarith) (by linarith) hθ hθ'
    (fun p hp => ⟨.of_forall fun _ => rfl, ?_⟩)
    (fun r hr => by rw [h1 _ (h5 _ r hr), add_sub_cancel_left])
    fun r hr => by rw [h2 _ (h5 _ r hr), add_sub_cancel_left]
  · ext ⟨s, y⟩
    constructor
    · rintro ⟨p, hp, h⟩
      rw [← show θ p.1 = s from congr($h.1), ← h3, ← h4]
      exact ⟨⟨hm hp.1.1, hm hp.1.2⟩, trivial⟩
    · rintro ⟨h, -⟩
      obtain ⟨r, hr, rfl⟩ := h6 h
      exact ⟨(r, y), ⟨hr, trivial⟩, rfl⟩
  · rcases hp with hp | hp | hp
    · have h6 : p.1 < a := by linarith
      exact ⟨K.link, hE.early ⟨h6.le, trivial⟩, hs p h6⟩
    · have h6 : b < p.1 := by linarith
      exact ⟨K'.link, hE.late ⟨h6.le, trivial⟩, hs' p h6⟩
    · exact ⟨G.link, hE.region ⟨trivial, subset_closure hp⟩, hE' ⟨trivial, subset_closure hp⟩⟩

end Time

end FurtherProofs.Orbifold
