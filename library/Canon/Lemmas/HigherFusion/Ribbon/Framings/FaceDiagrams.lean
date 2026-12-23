import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameExtension

/-!
# Framings of diagrams of spaces with faces

The unzips of the closures of the strata of a constructible bundle have faces, which the link maps
take to the unzips for the lower strata.  Let their tangent spaces be given as images of projections
in `ℝ³`, and let matrices be given for a map to `ℝ³` and for the derivatives of the link maps.  A
framing consists of invertible matrices, and of paths of matrices from these maps to the identity.
Framings over closed parts extend to the whole spaces: one stratum follows the other, and for each
one its faces, the last one first.

## Main definitions

* `HigherFusion.FaceDiagram`: the spaces with their faces, link maps and matrices.
* `HigherFusion.FaceDiagram.IsFraming`: the framings.

## Main results

* `HigherFusion.FaceDiagram.exists_isFraming`: framings over closed parts extend.
-/

open Matrix Set Topology TopologicalSpace unitInterval

namespace HigherFusion

/-- The extension by zero of a family of paths over the part `W`. -/
theorem continuousOn_extend {X : Type*} [TopologicalSpace X] {W S : Set X} (hS : S ⊆ W)
    {g : W → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ContinuousOn (fun z : W × I => g z.1 z.2) ((Subtype.val ⁻¹' S) ×ˢ univ)) :
    ContinuousOn (fun z : X × I => Function.extend Subtype.val g 0 z.1 z.2) (S ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hg.comp_continuous
    (f := fun z : ↥(S ×ˢ (univ : Set I)) => ((⟨z.1.1, hS z.2.1⟩ : W), z.1.2)) (by fun_prop)
    fun z => ⟨z.2.1, trivial⟩).congr fun z => ?_
  exact (congrFun (Subtype.val_injective.extend_apply g 0 ⟨z.1.1, hS z.2.1⟩) z.1.2).symm

/-- The extension of homotopies of frames from a closed part `C` to the part `S`. -/
theorem exists_extension_frames_on {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {S C : Set X} (hC : IsClosed C) (hCS : C ⊆ S) {Q b : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Continuous Q) (hQs : ∀ w, (Q w)ᵀ = Q w) (hQi : ∀ w, Q w * Q w = Q w)
    (hQr : ∀ w, 2 ≤ (Q w).rank) (hb : ContinuousOn b S) (hbQ : ∀ w ∈ S, b w * Q w = b w)
    (hbr : ∀ w ∈ S, 2 ≤ (b w).rank) (hbd : ∀ w ∈ S, 0 ≤ (b w).det)
    {e : X → I → Matrix (Fin 3) (Fin 3) ℝ}
    (he : ContinuousOn (fun z : X × I => e z.1 z.2) (C ×ˢ univ)) (he0 : ∀ w ∈ C, e w 0 * Q w = b w)
    (hed : ∀ w ∈ C, ∀ t, 0 < t → 0 < (e w t).det) :
    ∃ e' : X → I → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : X × I => e' z.1 z.2) (S ×ˢ univ) ∧ (∀ w ∈ S, e' w 0 * Q w = b w) ∧
        (∀ w ∈ S, ∀ t, 0 < t → 0 < (e' w t).det) ∧ ∀ w ∈ C, e' w = e w := by
  obtain ⟨g, hg, hgC, hg0, hgd⟩ := exists_extension_frames (X := S)
    (hC.preimage continuous_subtype_val) (hQ.comp continuous_subtype_val)
    (continuousOn_iff_continuous_domRestrict.1 hb) (fun w => hQs w) (fun w => hQi w)
    (fun w => hQr w) (fun w => hbQ w w.2) (fun w => hbr w w.2) (fun w => hbd w w.2)
    (e := fun z => e z.1 z.2)
    (he.comp (continuous_subtype_val.prodMap continuous_id).continuousOn
      fun z hz => ⟨hz.1, trivial⟩)
    (fun w hw => he0 w hw) (fun w hw => hed w hw)
  have hx (w : X) (hw : w ∈ S) :
      Function.extend Subtype.val (fun w t => g (w, t)) 0 w = fun t => g (⟨w, hw⟩, t) :=
    Subtype.val_injective.extend_apply (fun w t => g (w, t)) 0 ⟨w, hw⟩
  refine ⟨Function.extend Subtype.val (fun w t => g (w, t)) 0,
    continuousOn_extend Subset.rfl hg.continuousOn, fun w hw => ?_, fun w hw t ht => ?_,
    fun w hw => ?_⟩
  · rw [hx w hw]
    exact hg0 ⟨w, hw⟩
  · rw [hx w hw]
    exact hgd ⟨w, hw⟩ t ht
  · rw [hx w (hCS hw)]
    exact funext (hgC ⟨w, hCS hw⟩ hw)

/-- **Descent over the faces.**  Homotopies of frames are to be found over the closed sets `Y k`,
with the given values `b k` at time zero and `a k` over `A`, that the products with `G` take to each
other.  They exist if they extend from closed parts of each set `Y k`. -/
theorem exists_frames_on_faces {X : Type*} [TopologicalSpace X] {m : ℕ} {Y : Fin m → Set X}
    {A : Set X} (hY : ∀ k, IsClosed (Y k)) (hA : IsClosed A) {Q : X → Matrix (Fin 3) (Fin 3) ℝ}
    {b : Fin m → X → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Fin m → Fin m → X → I → Matrix (Fin 3) (Fin 3) ℝ}
    {a : Fin m → X → I → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ (k : Fin m) (C : Set X), IsClosed C → C ⊆ Y k → ∀ e : X → I → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : X × I => e z.1 z.2) (C ×ˢ univ) → (∀ w ∈ C, e w 0 * Q w = b k w) →
      (∀ w ∈ C, ∀ t, 0 < t → 0 < (e w t).det) → ∃ e' : X → I → Matrix (Fin 3) (Fin 3) ℝ,
        ContinuousOn (fun z : X × I => e' z.1 z.2) (Y k ×ˢ univ) ∧
        (∀ w ∈ Y k, e' w 0 * Q w = b k w) ∧ (∀ w ∈ Y k, ∀ t, 0 < t → 0 < (e' w t).det) ∧
          ∀ w ∈ C, e' w = e w)
    (hG : ∀ i k, i < k → ContinuousOn (fun z : X × I => G i k z.1 z.2) ((Y i ∩ Y k) ×ˢ univ))
    (hGpos : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → ∀ t, 0 < t → 0 < (G i k w t).det)
    (hGmul : ∀ i k l, i < k → k < l → ∀ w ∈ Y i, w ∈ Y k → w ∈ Y l → ∀ t,
      G i k w t * G k l w t = G i l w t)
    (hb : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → G i k w 0 * b k w = b i w)
    (ha : ∀ k, ContinuousOn (fun z : X × I => a k z.1 z.2) ((Y k ∩ A) ×ˢ univ))
    (hazero : ∀ k, ∀ w ∈ Y k, w ∈ A → a k w 0 * Q w = b k w)
    (hapos : ∀ k, ∀ w ∈ Y k, w ∈ A → ∀ t, 0 < t → 0 < (a k w t).det)
    (hamul : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → w ∈ A → ∀ t, a i w t = G i k w t * a k w t) :
    ∃ e : Fin m → X → I → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ k, ContinuousOn (fun z : X × I => e k z.1 z.2) (Y k ×ˢ univ)) ∧
      (∀ k, ∀ w ∈ Y k, e k w 0 * Q w = b k w) ∧
      (∀ k, ∀ w ∈ Y k, ∀ t, 0 < t → 0 < (e k w t).det) ∧
      (∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → ∀ t, e i w t = G i k w t * e k w t) ∧
      ∀ k, ∀ w ∈ Y k, w ∈ A → e k w = a k w := by
  classical
  suffices H : ∀ r : ℕ, ∃ e : Fin m → X → I → Matrix (Fin 3) (Fin 3) ℝ, ∀ k : Fin m, m ≤ k + r →
      ContinuousOn (fun z : X × I => e k z.1 z.2) (Y k ×ˢ univ) ∧
      (∀ w ∈ Y k, e k w 0 * Q w = b k w) ∧
      (∀ w ∈ Y k, ∀ t, 0 < t → 0 < (e k w t).det) ∧
      (∀ l, k < l → ∀ w ∈ Y k, w ∈ Y l → ∀ t, e k w t = G k l w t * e l w t) ∧
      ∀ w ∈ Y k, w ∈ A → e k w = a k w by
    obtain ⟨e, he⟩ := H m
    have he' k := he k (Nat.le_add_left m k)
    exact ⟨e, fun k => (he' k).1, fun k => (he' k).2.1, fun k => (he' k).2.2.1,
      fun i k hik => (he' i).2.2.2.1 k hik, fun k => (he' k).2.2.2.2⟩
  intro r
  induction r with
  | zero => exact ⟨fun _ _ _ => 0, fun k hk => absurd k.2 (by omega)⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih
    by_cases hr : r < m
    swap
    · exact ⟨e, fun k _ => he k (by omega)⟩
    let k : Fin m := ⟨m - 1 - r, by omega⟩
    have hk (l : Fin m) (hl : k < l) : m ≤ l + r := by
      have : m - 1 - r < l := hl
      omega
    -- the prescribed values
    let g : X → I → Matrix (Fin 3) (Fin 3) ℝ := fun w t => if w ∈ A then a k w t else
      if h : ∃ l, k < l ∧ w ∈ Y l then G k h.choose w t * e h.choose w t else 0
    have hg (l : Fin m) (hl : k < l) (w : X) (hwk : w ∈ Y k) (hwl : w ∈ Y l) (t : I) :
        g w t = G k l w t * e l w t := by
      by_cases hw : w ∈ A
      · rw [(he l (hk l hl)).2.2.2.2 w hwl hw]
        exact (if_pos hw).trans (hamul k l hl w hwk hwl hw t)
      · have hex : ∃ l, k < l ∧ w ∈ Y l := ⟨l, hl, hwl⟩
        refine (if_neg hw).trans ((dif_pos hex).trans ?_)
        obtain ⟨hl', hwl'⟩ := hex.choose_spec
        rcases lt_trichotomy l hex.choose with h' | h' | h'
        · rw [(he l (hk l hl)).2.2.2.1 _ h' w hwl hwl' t, ← mul_assoc,
            hGmul k l _ hl h' w hwk hwl hwl' t]
        · rw [← h']
        · rw [(he _ (hk _ hl')).2.2.2.1 _ h' w hwl' hwl t, ← mul_assoc,
            hGmul k _ l hl' h' w hwk hwl' hwl t]
    have hgA (w : X) (hw : w ∈ A) : g w = a k w := funext fun t => if_pos hw
    -- the pieces over which they are prescribed
    let C : Option (Fin m) → Set X := fun o => o.elim (Y k ∩ A) fun l => {w | k < l ∧ w ∈ Y k ∩ Y l}
    have hC (o) : IsClosed (C o) := by
      cases o with
      | none => exact (hY k).inter hA
      | some l =>
        by_cases hl : k < l
        · simpa [C, hl] using (hY k).inter (hY l)
        · simp [C, hl]
    have hsub : ⋃ o, C o ⊆ Y k := iUnion_subset fun o => by
      cases o with
      | none => exact inter_subset_left
      | some l => exact fun w hw => hw.2.1
    have hgc : ContinuousOn (fun z : X × I => g z.1 z.2) ((⋃ o, C o) ×ˢ univ) := by
      rw [iUnion_prod_const]
      refine (locallyFinite_of_finite _).continuousOn_iUnion (fun o => (hC o).prod isClosed_univ)
        fun o => ?_
      cases o with
      | none => exact (ha k).congr fun z hz => congrFun (hgA z.1 hz.1.2) z.2
      | some l =>
        by_cases hl : k < l
        · refine ContinuousOn.congr (f := fun z : X × I => G k l z.1 z.2 * e l z.1 z.2) ?_
            fun z hz => hg l hl z.1 hz.1.2.1 hz.1.2.2 z.2
          refine ((hG k l hl).mono ?_).mul ((he l (hk l hl)).1.mono ?_)
          · exact prod_mono_left fun w hw => hw.2
          · exact prod_mono_left fun w hw => hw.2.2
        · exact fun z hz => absurd hz.1.1 hl
    have hmem : ∀ w ∈ ⋃ o, C o, w ∈ Y k ∧ (w ∈ A ∨ ∃ l, k < l ∧ w ∈ Y l) := fun w hw => by
      obtain ⟨o, ho⟩ := mem_iUnion.1 hw
      cases o with
      | none => exact ⟨ho.1, Or.inl ho.2⟩
      | some l => exact ⟨ho.2.1, Or.inr ⟨l, ho.1, ho.2.2⟩⟩
    have hgz : ∀ w ∈ ⋃ o, C o, g w 0 * Q w = b k w := fun w hw => by
      obtain ⟨hwk, hwA | ⟨l, hl, hwl⟩⟩ := hmem w hw
      · rw [hgA w hwA, hazero k w hwk hwA]
      · rw [hg l hl w hwk hwl, mul_assoc, (he l (hk l hl)).2.1 w hwl, hb k l hl w hwk hwl]
    have hgp : ∀ w ∈ ⋃ o, C o, ∀ t, 0 < t → 0 < (g w t).det := fun w hw t ht => by
      obtain ⟨hwk, hwA | ⟨l, hl, hwl⟩⟩ := hmem w hw
      · rw [hgA w hwA]
        exact hapos k w hwk hwA t ht
      · rw [hg l hl w hwk hwl, Matrix.det_mul]
        exact mul_pos (hGpos k l hl w hwk hwl t ht) ((he l (hk l hl)).2.2.1 w hwl t ht)
    obtain ⟨e', hc, hz, hp, hx⟩ := h k (⋃ o, C o) (isClosed_iUnion_of_finite hC) hsub g hgc hgz hgp
    have hne {l : Fin m} (hl : k < l) : Function.update e k e' l = e l :=
      Function.update_of_ne hl.ne' _ _
    refine ⟨Function.update e k e', fun l hl => ?_⟩
    have hkl : k ≤ l := by
      change m - 1 - r ≤ (l : ℕ)
      omega
    obtain rfl | hkl := hkl.eq_or_lt
    · rw [Function.update_self]
      refine ⟨hc, hz, hp, fun i hi w hwk hwi t => ?_, fun w hwk hwA => ?_⟩
      · rw [hne hi, hx w (mem_iUnion.2 ⟨some i, hi, hwk, hwi⟩), hg i hi w hwk hwi]
      · rw [hx w (mem_iUnion.2 ⟨none, hwk, hwA⟩), hgA w hwA]
    · rw [hne hkl]
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := he l (hk l hkl)
      exact ⟨h₁, h₂, h₃, fun i hi => hne (hkl.trans hi) ▸ h₄ i hi, h₅⟩

variable {n : ℕ} {X : Fin (n + 1) → Type*} [∀ j, TopologicalSpace (X j)]

/-- Spaces in given ones `X j`, with faces that the link maps take to the spaces of lower index, and
with matrices for their tangent spaces, for a map of these to `ℝ³` and for the derivatives of the
link maps. -/
structure FaceDiagram (X : Fin (n + 1) → Type*) [∀ j, TopologicalSpace (X j)] where
  /-- The spaces. -/
  space : ∀ j, Set (X j)
  /-- The faces. -/
  face : ∀ _ j : Fin (n + 1), Set (X j)
  /-- The link maps. -/
  link : ∀ i j : Fin (n + 1), X j → X i
  /-- The projections to the tangent spaces. -/
  proj : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ
  /-- The map of the tangent spaces. -/
  map : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ
  /-- The derivatives of the link maps. -/
  deriv : ∀ _ j : Fin (n + 1), X j → Matrix (Fin 3) (Fin 3) ℝ
  isClosed_face : ∀ i j, i < j → IsClosed (face i j)
  continuousOn_link : ∀ i j, i < j → ContinuousOn (link i j) (space j ∩ face i j)
  link_space : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j → link i j w ∈ space i
  link_face : ∀ i j k, i < j → j < k → ∀ w ∈ space k, w ∈ face i k → w ∈ face j k →
    link j k w ∈ face i j
  link_link : ∀ i j k, i < j → j < k → ∀ w ∈ space k, w ∈ face i k → w ∈ face j k →
    link i j (link j k w) = link i k w
  continuousOn_proj : ∀ j, ContinuousOn (proj j) (space j)
  transpose_proj : ∀ j, ∀ w ∈ space j, (proj j w)ᵀ = proj j w
  proj_mul_proj : ∀ j, ∀ w ∈ space j, proj j w * proj j w = proj j w
  rank_proj : ∀ j, ∀ w ∈ space j, 2 ≤ (proj j w).rank
  continuousOn_map : ∀ j, ContinuousOn (map j) (space j)
  map_mul : ∀ j, ∀ w ∈ space j, map j w * proj j w = map j w
  rank_map : ∀ j, ∀ w ∈ space j, 2 ≤ (map j w).rank
  det_map : ∀ j, ∀ w ∈ space j, 0 ≤ (map j w).det
  continuousOn_deriv : ∀ i j, i < j → ContinuousOn (deriv i j) (space j ∩ face i j)
  deriv_mul : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j → deriv i j w * proj j w = deriv i j w
  mul_deriv : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j →
    proj i (link i j w) * deriv i j w = deriv i j w
  rank_deriv : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j → 2 ≤ (deriv i j w).rank
  det_deriv : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j → 0 ≤ (deriv i j w).det
  map_deriv : ∀ i j, i < j → ∀ w ∈ space j, w ∈ face i j →
    map i (link i j w) * deriv i j w = map j w
  deriv_deriv : ∀ i j k, i < j → j < k → ∀ w ∈ space k, w ∈ face i k → w ∈ face j k →
    deriv i j (link j k w) * deriv j k w = deriv i k w

namespace FaceDiagram

/-- The conditions on a framing over the part `S` of the space with index `j`: invertible matrices
`e j`, and paths `K j` from the given map and `F i j` from the derivatives to the identity. -/
structure IsFraming (D : FaceDiagram X) (j : Fin (n + 1)) (S : Set (X j))
    (e : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ) (K : ∀ j, X j → I → Matrix (Fin 3) (Fin 3) ℝ)
    (F : ∀ _ j : Fin (n + 1), X j → I → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  continuousOn : ContinuousOn (e j) S
  det_pos : ∀ w ∈ S, 0 < (e j w).det
  continuousOn_map : ContinuousOn (fun z : X j × I => K j z.1 z.2) (S ×ˢ univ)
  map_zero : ∀ w ∈ S, K j w 0 * e j w * D.proj j w = D.map j w
  map_one : ∀ w ∈ S, K j w 1 = 1
  det_map_pos : ∀ w ∈ S, ∀ t, 0 < t → 0 < (K j w t).det
  continuousOn_deriv : ∀ i < j,
    ContinuousOn (fun z : X j × I => F i j z.1 z.2) ((S ∩ D.face i j) ×ˢ univ)
  deriv_zero : ∀ i < j, ∀ w ∈ S, w ∈ D.face i j →
    F i j w 0 * e j w * D.proj j w = e i (D.link i j w) * D.deriv i j w
  deriv_one : ∀ i < j, ∀ w ∈ S, w ∈ D.face i j → F i j w 1 = 1
  det_deriv_pos : ∀ i < j, ∀ w ∈ S, w ∈ D.face i j → ∀ t, 0 < t → 0 < (F i j w t).det
  map_deriv : ∀ i < j, ∀ w ∈ S, w ∈ D.face i j → ∀ t, K i (D.link i j w) t * F i j w t = K j w t
  deriv_deriv : ∀ i k, i < k → k < j → ∀ w ∈ S, w ∈ D.face i j → w ∈ D.face k j → ∀ t,
    F i k (D.link k j w) t * F k j w t = F i j w t

/-- The conditions do not see changes of the matrices off the sets `S j`. -/
theorem IsFraming.congr {D : FaceDiagram X} {S : ∀ j, Set (X j)} (hSD : ∀ j, S j ⊆ D.space j)
    (hSl : ∀ i j, i < j → ∀ w ∈ S j, w ∈ D.face i j → D.link i j w ∈ S i)
    {e e' : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ} {K K' : ∀ j, X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    {F F' : ∀ _ j : Fin (n + 1), X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hag : ∀ j, ∀ w ∈ S j, e' j w = e j w ∧ K' j w = K j w ∧
      ∀ i < j, w ∈ D.face i j → F' i j w = F i j w) {j : Fin (n + 1)}
    (h : D.IsFraming j (S j) e K F) : D.IsFraming j (S j) e' K' F' where
  continuousOn := h.continuousOn.congr fun w hw => (hag j w hw).1
  det_pos w hw := (hag j w hw).1 ▸ h.det_pos w hw
  continuousOn_map := h.continuousOn_map.congr fun z hz => congrFun (hag j z.1 hz.1).2.1 z.2
  map_zero w hw := by
    rw [(hag j w hw).1, (hag j w hw).2.1, h.map_zero w hw]
  map_one w hw := (hag j w hw).2.1 ▸ h.map_one w hw
  det_map_pos w hw := (hag j w hw).2.1 ▸ h.det_map_pos w hw
  continuousOn_deriv i hi := (h.continuousOn_deriv i hi).congr fun z hz =>
    congrFun ((hag j z.1 hz.1.1).2.2 i hi hz.1.2) z.2
  deriv_zero i hi w hw hwi := by
    rw [(hag j w hw).1, (hag j w hw).2.2 i hi hwi, (hag i _ (hSl i j hi w hw hwi)).1,
      h.deriv_zero i hi w hw hwi]
  deriv_one i hi w hw hwi := (hag j w hw).2.2 i hi hwi ▸ h.deriv_one i hi w hw hwi
  det_deriv_pos i hi w hw hwi := (hag j w hw).2.2 i hi hwi ▸ h.det_deriv_pos i hi w hw hwi
  map_deriv i hi w hw hwi t := by
    rw [(hag j w hw).2.1, (hag j w hw).2.2 i hi hwi, (hag i _ (hSl i j hi w hw hwi)).2.1,
      h.map_deriv i hi w hw hwi]
  deriv_deriv i k hik hk w hw hwi hwk t := by
    rw [(hag j w hw).2.2 i (hik.trans hk) hwi, (hag j w hw).2.2 k hk hwk,
      (hag k _ (hSl k j hk w hw hwk)).2.2 i hik (D.link_face i k j hik hk w (hSD j hw) hwi hwk),
      h.deriv_deriv i k hik hk w hw hwi hwk]

/-- **One more space.**  A framing over closed parts, and over the whole spaces of index less than
`r`, extends to the whole space of index `r`. -/
theorem exists_step [∀ j, MetrizableSpace (X j)] (D : FaceDiagram X) (r : Fin (n + 1))
    {A : ∀ j, Set (X j)} (hA : ∀ j, IsClosed (A j))
    (hAl : ∀ i j, i < j → ∀ w ∈ D.space j, w ∈ A j → w ∈ D.face i j → D.link i j w ∈ A i)
    (hr : ∀ i < r, A i = univ) {e : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ}
    {K : ∀ j, X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    {F : ∀ _ j : Fin (n + 1), X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ j, D.IsFraming j (D.space j ∩ A j) e K F) :
    ∃ e' K' F', (∀ j, D.IsFraming j (D.space j ∩ Function.update A r univ j) e' K' F') ∧
      ∀ j, ∀ w ∈ D.space j ∩ A j, e' j w = e j w ∧ K' j w = K j w ∧
        ∀ i < j, w ∈ D.face i j → F' i j w = F i j w := by
  let Y : Fin (n + 2) → Set (D.space r) := Fin.cons (α := fun _ => Set (D.space r)) univ fun i =>
    {w | i < r ∧ w.1 ∈ D.face i r}
  let b : Fin (n + 2) → D.space r → Matrix (Fin 3) (Fin 3) ℝ :=
    Fin.cons (α := fun _ => D.space r → Matrix (Fin 3) (Fin 3) ℝ) (fun w => D.map r w)
      fun i w => e i (D.link i r w) * D.deriv i r w
  let a : Fin (n + 2) → D.space r → I → Matrix (Fin 3) (Fin 3) ℝ :=
    Fin.cons (α := fun _ => D.space r → I → Matrix (Fin 3) (Fin 3) ℝ) (fun w t => K r w t * e r w)
      fun i w t => F i r w t * e r w
  let G : Fin (n + 2) → Fin (n + 2) → D.space r → I → Matrix (Fin 3) (Fin 3) ℝ := fun i k =>
    Fin.cons (α := fun _ => D.space r → I → Matrix (Fin 3) (Fin 3) ℝ) 0
      (fun k' => Fin.cons (α := fun _ => D.space r → I → Matrix (Fin 3) (Fin 3) ℝ)
        (fun w t => K k' (D.link k' r w) t) (fun i' w t => F i' k' (D.link k' r w) t) i) k
  have hr' (i) (hi : i < r) (w : D.space r) (hw : w.1 ∈ D.face i r) :
      D.link i r w ∈ D.space i ∩ A i := ⟨D.link_space i r hi w w.2 hw, (hr i hi).ge trivial⟩
  have hf (i k) (hik : i < k) (hk : k < r) (w : D.space r) (hi : w.1 ∈ D.face i r)
      (hwk : w.1 ∈ D.face k r) : D.link k r w ∈ D.face i k := D.link_face i k r hik hk w w.2 hi hwk
  have hl (i k) (hik : i < k) (hk : k < r) (w : D.space r) (hi : w.1 ∈ D.face i r)
      (hwk : w.1 ∈ D.face k r) : D.link i k (D.link k r w) = D.link i r w :=
    D.link_link i k r hik hk w w.2 hi hwk
  have hY : ∀ k, IsClosed (Y k) := Fin.cases isClosed_univ fun i => by
    by_cases hi : i < r
    · change IsClosed {w : D.space r | i < r ∧ w.1 ∈ D.face i r}
      simp only [hi, true_and]
      exact (D.isClosed_face i r hi).preimage continuous_subtype_val
    · simp [Y, hi]
  have hlink (k) (T : Set (D.space r)) (hT : T ⊆ {w | k < r ∧ w.1 ∈ D.face k r}) :
      ContinuousOn (fun z : D.space r × I => (D.link k r z.1, z.2)) (T ×ˢ univ) := fun z hz =>
    ((((D.continuousOn_link k r (hT hz.1).1).comp continuous_subtype_val.continuousOn
      fun w hw => ⟨w.2, (hT hw).2⟩).prodMap continuousOn_id) z hz)
  have hG : ∀ i k, i < k →
      ContinuousOn (fun z : D.space r × I => G i k z.1 z.2) ((Y i ∩ Y k) ×ˢ univ) := by
    refine fun i => Fin.cases (fun hk => absurd hk (Fin.not_lt_zero _)) fun k => ?_
    refine Fin.cases (fun _ => ?_) (fun i hik => ?_) i
    · exact (h k).continuousOn_map.comp (hlink k _ fun w hw => hw.2) fun z hz =>
        ⟨hr' k hz.1.2.1 _ hz.1.2.2, trivial⟩
    · have hik := Fin.succ_lt_succ_iff.1 hik
      exact ((h k).continuousOn_deriv i hik).comp (hlink k _ fun w hw => hw.2) fun z hz =>
        ⟨⟨hr' k hz.1.2.1 _ hz.1.2.2, hf i k hik hz.1.2.1 _ hz.1.1.2 hz.1.2.2⟩, trivial⟩
  have hGpos : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → ∀ t, 0 < t → 0 < (G i k w t).det := by
    refine fun i => Fin.cases (fun hk => absurd hk (Fin.not_lt_zero _)) fun k => ?_
    refine Fin.cases (fun _ w _ hw t ht => ?_) (fun i hik w hwi hw t ht => ?_) i
    · exact (h k).det_map_pos _ (hr' k hw.1 _ hw.2) t ht
    · exact (h k).det_deriv_pos i (Fin.succ_lt_succ_iff.1 hik) _ (hr' k hw.1 _ hw.2)
        (hf i k (Fin.succ_lt_succ_iff.1 hik) hw.1 w hwi.2 hw.2) t ht
  have hGmul : ∀ i k l, i < k → k < l → ∀ w ∈ Y i, w ∈ Y k → w ∈ Y l → ∀ t,
      G i k w t * G k l w t = G i l w t := by
    refine fun i => Fin.cases (fun _ hk => absurd hk (Fin.not_lt_zero _)) fun k => ?_
    refine Fin.cases (fun _ hl => absurd hl (Fin.not_lt_zero _)) fun l => ?_
    refine Fin.cases (fun _ hkl w _ hk hw t => ?_) (fun i hik hkl w hi hk hw t => ?_) i
    · have hkl := Fin.succ_lt_succ_iff.1 hkl
      have := (h l).map_deriv k hkl _ (hr' l hw.1 _ hw.2) (hf k l hkl hw.1 w hk.2 hw.2) t
      rwa [hl k l hkl hw.1 w hk.2 hw.2] at this
    · have hkl := Fin.succ_lt_succ_iff.1 hkl
      have hik := Fin.succ_lt_succ_iff.1 hik
      have := (h l).deriv_deriv i k hik hkl _ (hr' l hw.1 _ hw.2)
        (hf i l (hik.trans hkl) hw.1 w hi.2 hw.2) (hf k l hkl hw.1 w hk.2 hw.2) t
      rwa [hl k l hkl hw.1 w hk.2 hw.2] at this
  have hb : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → G i k w 0 * b k w = b i w := by
    refine fun i => Fin.cases (fun hk => absurd hk (Fin.not_lt_zero _)) fun k => ?_
    refine Fin.cases (fun _ w _ hk => ?_) (fun i hik w hi hk => ?_) i
    · change K k (D.link k r w) 0 * (e k (D.link k r w) * D.deriv k r w) = D.map r w
      rw [← D.map_deriv k r hk.1 w w.2 hk.2, ← (h k).map_zero _ (hr' k hk.1 _ hk.2), mul_assoc,
        mul_assoc, D.mul_deriv k r hk.1 w w.2 hk.2]
    · have hik := Fin.succ_lt_succ_iff.1 hik
      change F i k (D.link k r w) 0 * (e k (D.link k r w) * D.deriv k r w) =
        e i (D.link i r w) * D.deriv i r w
      have := (h k).deriv_zero i hik _ (hr' k hk.1 _ hk.2) (hf i k hik hk.1 w hi.2 hk.2)
      rw [← D.mul_deriv k r hk.1 w w.2 hk.2, ← mul_assoc, ← mul_assoc, this, mul_assoc,
        D.deriv_deriv i k r hik hk.1 w w.2 hi.2 hk.2, hl i k hik hk.1 w hi.2 hk.2]
  have hec : ContinuousOn (fun z : X r × I => e r z.1) ((D.space r ∩ A r) ×ˢ univ) :=
    (h r).continuousOn.comp continuousOn_fst fun z hz => hz.1
  have hval : Continuous fun z : D.space r × I => (z.1.1, z.2) := by fun_prop
  have ha : ∀ k, ContinuousOn (fun z : D.space r × I => a k z.1 z.2)
      ((Y k ∩ Subtype.val ⁻¹' A r) ×ˢ univ) := by
    refine Fin.cases ?_ fun k z hz => ?_
    · exact ((h r).continuousOn_map.mul hec).comp hval.continuousOn
        fun z hz => ⟨⟨z.1.2, hz.1.2⟩, trivial⟩
    · exact (((h r).continuousOn_deriv k hz.1.1.1).mul (hec.mono (prod_mono_left inter_subset_left))
        |>.comp hval.continuousOn fun z hz => ⟨⟨⟨z.1.2, hz.1.2⟩, hz.1.1.2⟩, trivial⟩) z hz
  have hazero : ∀ k, ∀ w ∈ Y k, w ∈ Subtype.val ⁻¹' A r → a k w 0 * D.proj r w = b k w :=
    Fin.cases (fun w _ hw => (h r).map_zero w ⟨w.2, hw⟩) fun k w hk hw =>
      (h r).deriv_zero k hk.1 w ⟨w.2, hw⟩ hk.2
  have hapos : ∀ k, ∀ w ∈ Y k, w ∈ Subtype.val ⁻¹' A r → ∀ t, 0 < t → 0 < (a k w t).det := by
    refine Fin.cases (fun w _ hw t ht => ?_) fun k w hk hw t ht => ?_
    · exact (mul_pos ((h r).det_map_pos w ⟨w.2, hw⟩ t ht) ((h r).det_pos w ⟨w.2, hw⟩)).trans_eq
        (Matrix.det_mul _ _).symm
    · exact (mul_pos ((h r).det_deriv_pos k hk.1 w ⟨w.2, hw⟩ hk.2 t ht)
        ((h r).det_pos w ⟨w.2, hw⟩)).trans_eq (Matrix.det_mul _ _).symm
  have hamul : ∀ i k, i < k → ∀ w ∈ Y i, w ∈ Y k → w ∈ Subtype.val ⁻¹' A r → ∀ t,
      a i w t = G i k w t * a k w t := by
    refine fun i => Fin.cases (fun hk => absurd hk (Fin.not_lt_zero _)) fun k => ?_
    refine Fin.cases (fun _ w _ hk hw t => ?_) (fun i hik w hi hk hw t => ?_) i
    · exact (congrArg (· * e r w) ((h r).map_deriv k hk.1 w ⟨w.2, hw⟩ hk.2 t)).symm.trans
        (mul_assoc ..)
    · exact (congrArg (· * e r w) ((h r).deriv_deriv i k (Fin.succ_lt_succ_iff.1 hik) hk.1 w
        ⟨w.2, hw⟩ hi.2 hk.2 t)).symm.trans (mul_assoc ..)
  have hL : ∀ (k : Fin (n + 2)) (C : Set (D.space r)), IsClosed C → C ⊆ Y k →
      ∀ e : D.space r → I → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : D.space r × I => e z.1 z.2) (C ×ˢ univ) →
      (∀ w ∈ C, e w 0 * D.proj r w = b k w) → (∀ w ∈ C, ∀ t, 0 < t → 0 < (e w t).det) →
      ∃ e' : D.space r → I → Matrix (Fin 3) (Fin 3) ℝ,
        ContinuousOn (fun z : D.space r × I => e' z.1 z.2) (Y k ×ˢ univ) ∧
        (∀ w ∈ Y k, e' w 0 * D.proj r w = b k w) ∧ (∀ w ∈ Y k, ∀ t, 0 < t → 0 < (e' w t).det) ∧
          ∀ w ∈ C, e' w = e w := by
    have key (k C) (hC : IsClosed C) (hCY : C ⊆ Y k) (hbc : ContinuousOn (b k) (Y k))
        (hbQ : ∀ w ∈ Y k, b k w * D.proj r w = b k w) (hbr : ∀ w ∈ Y k, 2 ≤ (b k w).rank)
        (hbd : ∀ w ∈ Y k, 0 ≤ (b k w).det) (e he h0 hd) :=
      exists_extension_frames_on hC hCY (Q := fun w => D.proj r w)
        (continuousOn_iff_continuous_domRestrict.1 (D.continuousOn_proj r))
        (fun w => D.transpose_proj r w w.2) (fun w => D.proj_mul_proj r w w.2)
        (fun w => D.rank_proj r w w.2) hbc hbQ hbr hbd (e := e) he h0 hd
    refine Fin.cases (fun C hC hCY => key 0 C hC hCY
      (continuousOn_iff_continuous_domRestrict.1 (D.continuousOn_map r)).continuousOn
      (fun w _ => D.map_mul r w w.2) (fun w _ => D.rank_map r w w.2) fun w _ => D.det_map r w w.2)
      fun k C hC hCY => key k.succ C hC hCY (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
        fun w hw => ?_
    · exact (((h k).continuousOn.comp (D.continuousOn_link k r hw.1)
        fun w hw' => ⟨D.link_space k r hw.1 w hw'.1 hw'.2, (hr k hw.1).ge trivial⟩).mul
          (D.continuousOn_deriv k r hw.1)).comp continuous_subtype_val.continuousOn
            (fun w hw => ⟨w.2, hw.2⟩) w hw
    · exact (mul_assoc ..).trans (congrArg _ (D.deriv_mul k r hw.1 w w.2 hw.2))
    · exact (D.rank_deriv k r hw.1 w w.2 hw.2).trans_eq (Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((h k).det_pos _ (hr' k hw.1 _ hw.2)).ne'.isUnit).symm
    · exact (mul_nonneg ((h k).det_pos _ (hr' k hw.1 _ hw.2)).le
        (D.det_deriv k r hw.1 w w.2 hw.2)).trans_eq (Matrix.det_mul _ _).symm
  obtain ⟨E, hE, hE0, hEd, hEm, hEa⟩ := exists_frames_on_faces hY
    ((hA r).preimage continuous_subtype_val) hL hG hGpos hGmul hb ha hazero hapos hamul
  -- the new matrices
  let c : D.space r → Matrix (Fin 3) (Fin 3) ℝ := fun w => E 0 w 1
  have hc (w) : 0 < (c w).det := hEd 0 w trivial 1 zero_lt_one
  have hcu (w) : IsUnit (c w).det := (hc w).ne'.isUnit
  have hcA (w : D.space r) (hw : w.1 ∈ A r) : c w = e r w := by
    refine (congrFun (hEa 0 w trivial hw) 1).trans ?_
    change K r w 1 * e r w = e r w
    rw [(h r).map_one w ⟨w.2, hw⟩, one_mul]
  let H : Fin (n + 2) → D.space r → I → Matrix (Fin 3) (Fin 3) ℝ := fun k w t => E k w t * (c w)⁻¹
  have hHa (k) (w : D.space r) (hwk : w ∈ Y k) (hw : w.1 ∈ A r) (B : I → Matrix (Fin 3) (Fin 3) ℝ)
      (hB : ∀ t, a k w t = B t * e r w) : H k w = B := funext fun t => by
    have hu : IsUnit (e r w).det := ((h r).det_pos w ⟨w.2, hw⟩).ne'.isUnit
    change E k w t * (c w)⁻¹ = B t
    rw [hEa k w hwk hw, hcA w hw, hB, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  have hcx (w : D.space r) : Function.extend Subtype.val c 0 w = c w :=
    Subtype.val_injective.extend_apply c 0 w
  have hHx (k) (w : D.space r) : Function.extend Subtype.val (H k) 0 w = H k w :=
    Subtype.val_injective.extend_apply (H k) 0 w
  let e' := Function.update e r (Function.extend Subtype.val c 0)
  let K' := Function.update K r (Function.extend Subtype.val (H 0) 0)
  let F' : ∀ _ j : Fin (n + 1), X j → I → Matrix (Fin 3) (Fin 3) ℝ := fun i =>
    Function.update (F i) r (Function.extend Subtype.val (H i.succ) 0)
  have he'r (w : D.space r) : e' r w = c w :=
    (congrFun (Function.update_self r _ e) w.1).trans (hcx w)
  have hK'r (w : D.space r) : K' r w = H 0 w :=
    (congrFun (Function.update_self r _ K) w.1).trans (hHx 0 w)
  have hF'r (i) (w : D.space r) : F' i r w = H i.succ w :=
    (congrFun (Function.update_self r _ (F i)) w.1).trans (hHx i.succ w)
  have he'i {i} (hi : i ≠ r) (w) : e' i w = e i w := congrFun (Function.update_of_ne hi _ e) w
  have hK'i {i} (hi : i ≠ r) (w) : K' i w = K i w := congrFun (Function.update_of_ne hi _ K) w
  have hF'i {k} (hk : k ≠ r) (i w) : F' i k w = F i k w :=
    congrFun (Function.update_of_ne hk _ (F i)) w
  have hag : ∀ j, ∀ w ∈ D.space j ∩ A j, e' j w = e j w ∧ K' j w = K j w ∧
      ∀ i < j, w ∈ D.face i j → F' i j w = F i j w := fun j w hw => by
    by_cases hj : j = r
    · subst hj
      exact ⟨(he'r ⟨w, hw.1⟩).trans (hcA _ hw.2),
        (hK'r ⟨w, hw.1⟩).trans (hHa 0 _ trivial hw.2 _ fun _ => rfl), fun i hi hwi =>
          (hF'r i ⟨w, hw.1⟩).trans (hHa i.succ _ ⟨hi, hwi⟩ hw.2 _ fun _ => rfl)⟩
    · exact ⟨he'i hj w, hK'i hj w, fun i _ _ => hF'i hj i w⟩
  refine ⟨e', K', F', fun j => ?_, hag⟩
  by_cases hj : j = r
  swap
  · rw [Function.update_of_ne hj]
    exact (h j).congr (fun _ => inter_subset_left)
      (fun i j hij w hw hwi => ⟨D.link_space i j hij w hw.1 hwi, hAl i j hij w hw.1 hw.2 hwi⟩) hag
  subst hj
  rw [Function.update_self, inter_univ]
  have hcc : Continuous c := by
    rw [← continuousOn_univ]
    exact (hE 0).comp (f := fun w : D.space j => (w, (1 : I))) (by fun_prop)
      fun w _ => ⟨trivial, trivial⟩
  have hci : Continuous fun w => (c w)⁻¹ := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hcc.matrix_det.inv₀ fun w => (hc w).ne').smul hcc.matrix_adjugate
  have hHc (k) : ContinuousOn (fun z : D.space j × I => H k z.1 z.2) (Y k ×ˢ univ) :=
    (hE k).mul (hci.comp continuous_fst).continuousOn
  have hHp (k w) (hw : w ∈ Y k) (t : I) (ht : 0 < t) : 0 < (H k w t).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (hEd k w hw t ht) (inv_pos.2 (hc w))
  have hHz (k w) (hw : w ∈ Y k) : H k w 0 * c w * D.proj j w = b k w := by
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hcu w), hE0 k w hw]
  have hH1 (i) (hi : i < j) (w : D.space j) (hw : w.1 ∈ D.face i j) : H i.succ w 1 = 1 := by
    refine (congrArg (· * (c w)⁻¹) ?_).trans (Matrix.mul_nonsing_inv _ (hcu w))
    refine Eq.trans ?_ (hEm 0 i.succ (Fin.succ_pos i) w trivial ⟨hi, hw⟩ 1).symm
    exact (one_mul _).symm.trans (congrArg (· * E i.succ w 1)
      ((h i).map_one (D.link i j w) (hr' i hi _ hw)).symm)
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcc.congr fun w => (he'r w).symm
  · exact fun w hw => (hc ⟨w, hw⟩).trans_eq (congrArg _ (he'r ⟨w, hw⟩).symm)
  · refine (continuousOn_extend Subset.rfl ((hHc 0).mono (prod_mono_left fun _ _ => trivial))).congr
      fun z _ => congrFun (congrFun (Function.update_self j _ K) z.1) z.2
  · intro w hw
    rw [hK'r ⟨w, hw⟩, he'r ⟨w, hw⟩]
    exact hHz 0 ⟨w, hw⟩ trivial
  · intro w hw
    rw [hK'r ⟨w, hw⟩]
    exact Matrix.mul_nonsing_inv _ (hcu _)
  · intro w hw t ht
    rw [hK'r ⟨w, hw⟩]
    exact hHp 0 ⟨w, hw⟩ trivial t ht
  · exact fun i hi => (continuousOn_extend inter_subset_left ((hHc i.succ).mono
      (prod_mono_left fun w hw => ⟨hi, hw.2⟩))).congr
        fun z _ => congrFun (congrFun (Function.update_self j _ (F i)) z.1) z.2
  · intro i hi w hw hwi
    rw [hF'r i ⟨w, hw⟩, he'r ⟨w, hw⟩, he'i hi.ne]
    exact hHz i.succ ⟨w, hw⟩ ⟨hi, hwi⟩
  · intro i hi w hw hwi
    rw [hF'r i ⟨w, hw⟩]
    exact hH1 i hi ⟨w, hw⟩ hwi
  · intro i hi w hw hwi t ht
    rw [hF'r i ⟨w, hw⟩]
    exact hHp i.succ ⟨w, hw⟩ ⟨hi, hwi⟩ t ht
  · intro i hi w hw hwi t
    rw [hK'i hi.ne, hF'r i ⟨w, hw⟩, hK'r ⟨w, hw⟩]
    exact (mul_assoc ..).symm.trans (congrArg (· * (c ⟨w, hw⟩)⁻¹)
      (hEm 0 i.succ (Fin.succ_pos i) ⟨w, hw⟩ trivial ⟨hi, hwi⟩ t).symm)
  · intro i k hik hk w hw hwi hwk t
    rw [hF'i hk.ne, hF'r k ⟨w, hw⟩, hF'r i ⟨w, hw⟩]
    exact (mul_assoc ..).symm.trans (congrArg (· * (c ⟨w, hw⟩)⁻¹)
      (hEm i.succ k.succ (Fin.succ_lt_succ_iff.2 hik) ⟨w, hw⟩ ⟨hik.trans hk, hwi⟩ ⟨hk, hwk⟩ t).symm)

/-- **Framings extend** from closed parts to the whole spaces. -/
theorem exists_isFraming [∀ j, MetrizableSpace (X j)] (D : FaceDiagram X) {A : ∀ j, Set (X j)}
    (hA : ∀ j, IsClosed (A j))
    (hAl : ∀ i j, i < j → ∀ w ∈ D.space j, w ∈ A j → w ∈ D.face i j → D.link i j w ∈ A i)
    {e : ∀ j, X j → Matrix (Fin 3) (Fin 3) ℝ} {K : ∀ j, X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    {F : ∀ _ j : Fin (n + 1), X j → I → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ j, D.IsFraming j (D.space j ∩ A j) e K F) :
    ∃ e' K' F', (∀ j, D.IsFraming j (D.space j) e' K' F') ∧ ∀ j, ∀ w ∈ D.space j ∩ A j,
      e' j w = e j w ∧ K' j w = K j w ∧ ∀ i < j, w ∈ D.face i j → F' i j w = F i j w := by
  classical
  let S : ℕ → ∀ j, Set (X j) := fun r j => if j < r then univ else A j
  have hAS (r j) : A j ⊆ S r j := by
    change A j ⊆ if _ then _ else _
    split_ifs
    exacts [subset_univ _, Subset.rfl]
  suffices H : ∀ r ≤ n + 1, ∃ e' K' F', (∀ j, D.IsFraming j (D.space j ∩ S r j) e' K' F') ∧
      ∀ j, ∀ w ∈ D.space j ∩ A j, e' j w = e j w ∧ K' j w = K j w ∧
        ∀ i < j, w ∈ D.face i j → F' i j w = F i j w by
    obtain ⟨e', K', F', h', hag⟩ := H (n + 1) le_rfl
    refine ⟨e', K', F', fun j => ?_, hag⟩
    simpa only [S, if_pos j.2, inter_univ] using h' j
  intro r
  induction r with
  | zero => exact fun _ => ⟨e, K, F, h, fun j w _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨e₁, K₁, F₁, h₁, hag₁⟩ := ih (Nat.le_of_succ_le hr)
    have hS (j) : IsClosed (S r j) := by
      change IsClosed (if _ then _ else _)
      split_ifs
      exacts [isClosed_univ, hA j]
    have hSl (i j) (hij : i < j) (w) (hwj : w ∈ D.space j) (hw : w ∈ S r j) (hwi : w ∈ D.face i j) :
        D.link i j w ∈ S r i := by
      by_cases hi : (i : ℕ) < r
      · exact (if_pos hi : S r i = univ).ge trivial
      · have hj : ¬ (j : ℕ) < r := fun h => hi ((Fin.lt_def.1 hij).trans h)
        exact hAS r i (hAl i j hij w hwj ((if_neg hj : S r j = A j).le hw) hwi)
    obtain ⟨e₂, K₂, F₂, h₂, hag₂⟩ := D.exists_step ⟨r, hr⟩ hS hSl (fun i hi => if_pos hi) h₁
    refine ⟨e₂, K₂, F₂, fun j => ?_, fun j w hw => ?_⟩
    · convert h₂ j using 2
      rcases eq_or_ne j ⟨r, hr⟩ with rfl | hj
      · rw [Function.update_self]
        exact if_pos (Nat.lt_succ_self r)
      · rw [Function.update_of_ne hj]
        have : (j : ℕ) ≠ r := fun h => hj (Fin.ext h)
        exact if_congr (by omega) rfl rfl
    · obtain ⟨a₁, a₂, a₃⟩ := hag₁ j w hw
      obtain ⟨b₁, b₂, b₃⟩ := hag₂ j w ⟨hw.1, hAS r j hw.2⟩
      exact ⟨b₁.trans a₁, b₂.trans a₂, fun i hi hwi => (b₃ i hi hwi).trans (a₃ i hi hwi)⟩

end FaceDiagram

end HigherFusion
