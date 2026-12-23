/-
The law for necks which are cut and joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Crossing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JointHoles

/-!
# Two necks are cut and joined crosswise

If the largest rate contributes to two necks around a surface, it contributes to the new neck of a
space in which these are cut and joined crosswise.

## Main results

* `FurtherProofs.PropertyP.HasExchange.cross`
-/

open scoped Manifold ContDiff Quaternion Topology Polynomial
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

theorem sequenceForm_mul (c : ℂ) (u : ℕ → ℂ) (p : ℂ[X]) :
    sequenceForm (fun i => c * u i) p = c * sequenceForm u p :=
  congrArg (· p) (((Polynomial.basisMonomials ℂ).constr ℂ).map_smul c u)

namespace SurfaceNeck

variable {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ} {K K' : SurfaceNeck} {X : TwistedSpace}
  {k k' : K.piece → X.toPiece}

theorem places_congr {k₁ k₂ : K.piece → X.toPiece} (h₁ : Piece.IsPart k₁) (h₂ : Piece.IsPart k₂)
    (h : k₁ = k₂) (m : ℕ) : K.places h₁ m = K.places h₂ m := by
  subst h
  rfl

theorem zeros_subset_of_mem_places (hk : Piece.IsPart k) {m : ℕ} {p : Place X.toPiece}
    (hp : p ∈ K.places hk m) : p.zeros ⊆ range k := fun _ hx =>
  image_subset_range _ _ ((Slab.region_of_mem_places hp).subset hx.1)

theorem isSeparated_append (hk : Piece.IsPart k) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) (m : ℕ) : IsSeparated (K.places hk m ++ l) :=
  List.pairwise_append.2 ⟨isSeparated_places hk m, hl, fun _ hp _ hp' =>
    ((hlk _ hp').mono_right (zeros_subset_of_mem_places hk hp)).symm⟩

/-- **Copies of surfaces in two necks** may be put into smaller necks. -/
theorem number_two_subNecks (hn : IsInvariant n) (hX : X.IsConnected) (hk : Piece.IsPart k)
    (hk' : Piece.IsPart k') (hkk' : Disjoint (range k) (range k')) {τ : K.piece → K.piece}
    (hτ : Piece.IsPart τ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hτb : ∀ x, K.base (τ x) = (subPlane t (K.plane x), (K.base x).2)) {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (hlk : ∀ p ∈ l, Disjoint p.zeros (range k))
    (hlk' : ∀ p ∈ l, Disjoint p.zeros (range k')) (i j : ℕ) :
    n X (K.places hk i ++ (K.places hk' j ++ l)) =
      n X (K.places (hk.comp hτ) i ++ (K.places (hk'.comp hτ) j ++ l)) := by
  have h1 : ∀ p ∈ K.places hk' j ++ l, Disjoint p.zeros (range k) :=
    List.forall_mem_append.2 ⟨fun p hp => hkk'.symm.mono_left (zeros_subset_of_mem_places hk' hp),
      hlk⟩
  have h2 : ∀ p ∈ K.places (hk.comp hτ) i ++ l, Disjoint p.zeros (range k') :=
    List.forall_mem_append.2 ⟨fun p hp => hkk'.mono_left ((zeros_subset_of_mem_places _ hp).trans
      (range_comp_subset_range _ _)), hlk'⟩
  have h3 : ∀ f : K.piece → X.toPiece, range (f ∘ τ) ⊆ range f := fun f =>
    range_comp_subset_range τ f
  have h4 := isSeparated_append hk' hl hlk' j
  have h5 := isSeparated_append (hk.comp hτ) hl (fun p hp => (hlk p hp).mono_right (h3 k)) i
  rw [number_subNeck hn hX hk hτ ht hτb h4 h1 i, hn.perm hX (isSeparated_append (hk.comp hτ) h4
    (fun p hp => (h1 p hp).mono_right (h3 k)) i) (List.perm_append_comm_assoc _ _ _),
    number_subNeck hn hX hk' hτ ht hτb h5 h2 j]
  exact hn.perm hX (isSeparated_append (hk'.comp hτ) h5
    (fun p hp => (h2 p hp).mono_right (h3 k')) j) (List.perm_append_comm_assoc _ _ _)

end SurfaceNeck

/-- **Two necks are cut and joined crosswise.** -/
theorem HasExchange.cross {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ} (hN : HasExchange n α σ)
    (hH : HasHoles n) (hn : IsInvariant n) {K K' : SurfaceNeck} {X : TwistedSpace}
    {k k' : K.piece → X.toPiece} (hk : K.IsIn X k) (hk' : K.IsIn X k') {l : List (Place X.toPiece)}
    {r : ℂ} {W : Piece (Fin 2 → ℤˣ) pairTwist} {w : W → ℍ[ℝ]} {c : K.piece → W} {c' : K'.piece → W}
    (hc : Piece.IsPart c) (hc' : Piece.IsPart c') {m : K.cut hc → X.toPiece} (hX : X.IsConnected)
    (hW : (K.cut hc).IsConnected) (hl : IsSeparated l) (hK : 0 < K.complexity)
    (hr : r ∈ σ K.complexity) (hr' : ‖r‖ = α * K.complexity / 2)
    (h0 : sequenceForm (fun i => sequenceForm (fun j =>
      n X (K.places hk.isPart i ++ (K.places hk'.isPart j ++ l)))
        (Lagrange.basis (σ K.complexity) id r)) (Lagrange.basis (σ K.complexity) id r) ≠ 0)
    (hkk' : Disjoint (range k) (range k'))
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k ∪ range k' ∪ range m))
    (hcc' : Disjoint (range c) (range c')) (hm : K.IsJoint k k' w hc m)
    (hcw' : Piece.CarriesField c' (fun x => normalField K'.normal (K'.base x).2) w) :
    ∃ (Y : TwistedSpace) (s : K'.cut hc' → Y.toPiece) (k₁ : K.piece → Y.toPiece)
      (hk₁ : K.IsIn Y k₁) (l₁ : List (Place Y.toPiece)), Y.IsConnected ∧ IsSeparated l₁ ∧
        (∀ p ∈ l₁, Disjoint p.zeros (range s)) ∧ Piece.IsPart s ∧
        Piece.CarriesField s (fun x => w x.1) Y.complexField ∧ (∀ x h, k₁ x = s ⟨c x, h⟩) ∧
        sequenceForm (fun i => n Y (K.places hk₁.isPart i ++ l₁))
          (Lagrange.basis (σ K.complexity) id r) ≠ 0 := by
  obtain ⟨σ', hσ, hσf, hσb⟩ := K.exists_subNeck (j := 0) (by simp)
  have hcK' : ∀ x, c x ∈ K'.outside hc' := fun x ⟨y, _, hy⟩ =>
    disjoint_range_iff.1 hcc' x y hy.symm
  obtain ⟨hp, hf⟩ := hc.codRestrict hm.carriesField_neck (K'.outside hc') (K'.smul_mem_outside hc')
    hcK'
  obtain ⟨L, Z, e, k₁, k₁', O, m₁, hZ, he, hL, hk₁, hk₁', hek, hek', hO, hm₁, hmO, hem⟩ :=
    hm.exists_isCrossing hn hH hX hk hk' hkk' hW hc' hcw' hcc' hσ hσf hσb (hp.comp hσ)
      (hf.comp hσf hp hσ) fun _ => rfl
  have hw : Piece.IsField w := Piece.isField_of_carriesField fun y => by
    have hv := Piece.isEmbedding_val (K.outside hc) (K.smul_mem_outside hc)
    by_cases hy : y ∈ K.outside hc
    · exact ⟨K.cut hc, _, _, hv.isPart, hv.carriesField fun _ => rfl,
        hm.carriesField.isField hm.isPart X.isField, (⟨y, hy⟩ : K.outside hc), rfl⟩
    · obtain ⟨x, -, rfl⟩ := not_not.1 hy
      exact ⟨K.piece, c, _, hc, hm.carriesField_neck,
        hk.carriesField.isField hk.isPart X.isField, x, rfl⟩
  have hw' : Piece.IsField (X := K'.cut hc') fun x : K'.outside hc' => w x.1 := by
    have hv := Piece.isEmbedding_val (K'.outside hc') (K'.smul_mem_outside hc')
    exact (hv.carriesField fun _ => rfl).isField hv.isPart hw
  obtain ⟨ν, _, i, a, b, V, hV, Y, c₂, ι, s, ⟨hai, hbi, habj⟩, hab, hends, hex, hY, hs, hsf, hcs,
    hιs, hdis⟩ := hO.exists_isExchange hZ hk₁ hk₁' hw' (hp.comp hσ) hm₁ hmO
  -- the numbers
  obtain ⟨ε, l₁, hl₁, hnum⟩ := he.exists_places hn hX fun p hp q hq =>
    (hlk p hp).mono_right (hL q hq).1
  have hlk₁ : ∀ p ∈ l, Disjoint p.zeros (range k) := fun p hp =>
    (hlk p hp).mono_right (subset_union_left.trans subset_union_left)
  have hlk₂ : ∀ p ∈ l, Disjoint p.zeros (range k') := fun p hp =>
    (hlk p hp).mono_right (subset_union_right.trans subset_union_left)
  have key : ∀ i j, IsSeparated (K.places hk₁.isPart i ++ (K.places hk₁'.isPart j ++ l₁)) ∧
      n X (K.places hk.isPart i ++ (K.places hk'.isPart j ++ l)) =
        ε * n Z (K.places hk₁.isPart i ++ (K.places hk₁'.isPart j ++ l₁)) := fun i j => by
    have h1 := SurfaceNeck.forall₂_isImage_places hk₁.isPart he.isPart i
    have h2 := SurfaceNeck.forall₂_isImage_places hk₁'.isPart he.isPart j
    rw [SurfaceNeck.places_congr _ (hk.isPart.comp hσ) (funext hek)] at h1
    rw [SurfaceNeck.places_congr _ (hk'.isPart.comp hσ) (funext hek')] at h2
    rw [SurfaceNeck.number_two_subNecks hn hX hk.isPart hk'.isPart hkk' hσ (by simp) hσb hl hlk₁
      hlk₂, ← List.append_assoc, ← List.append_assoc]
    refine hnum _ _ (List.rel_append h1 h2) ?_ (List.forall_mem_append.2
      ⟨fun p hp q hq => (hL q hq).2.1.mono_left (SurfaceNeck.zeros_subset_of_mem_places _ hp),
        fun p hp q hq => (hL q hq).2.2.mono_left (SurfaceNeck.zeros_subset_of_mem_places _ hp)⟩)
    rw [List.append_assoc]
    exact SurfaceNeck.isSeparated_append _ (SurfaceNeck.isSeparated_append _ hl (fun p hp =>
      (hlk₂ p hp).mono_right (range_comp_subset_range _ _)) j) (List.forall_mem_append.2
        ⟨fun p hp => (hkk'.symm.mono_right (range_comp_subset_range _ _)).mono_left
          ((SurfaceNeck.zeros_subset_of_mem_places _ hp).trans (range_comp_subset_range _ _)),
          fun p hp => (hlk₁ p hp).mono_right (range_comp_subset_range _ _)⟩) i
  have hl₁s : IsSeparated l₁ := by simpa [SurfaceNeck.places, Slab.places] using (key 0 0).1
  simp only [(key _ _).2, Int.cast_mul, sequenceForm_mul] at h0
  have hem' := hl₁ (· ∉ range k ∪ range k' ∪ range m) fun p hp => disjoint_left.1 (hlk p hp)
  have hl₁k : ∀ p ∈ l₁, Disjoint p.zeros (range k₁ ∪ range k₁') := fun p hp => by
    refine disjoint_left.2 fun x hx hxk => hem' p hp x hx (.inl ?_)
    rcases hxk with ⟨z, rfl⟩ | ⟨z, rfl⟩
    exacts [.inl ⟨_, (hek z).symm⟩, .inr ⟨_, (hek' z).symm⟩]
  obtain ⟨l', hl', hlz, hne⟩ := hN hk₁ hk₁' i (hex.isIn i) hZ hY hO.disjoint hai hbi habj hab hends
    hex hl₁s hl₁k hK hr hr' (right_ne_zero_of_mul h0)
  have hls : ∀ p ∈ l', Disjoint p.zeros (range s) := fun p hp => by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨y, rfl⟩
    rcases hlz p hp _ hy with ⟨x, hx, p', hp', hxp⟩ | ⟨j, hj, hyj⟩
    · obtain ⟨z, hz⟩ := hιs x y hx
      exact hem' p' hp' _ hxp (.inr (hz ▸ hem z))
    · exact disjoint_left.1 (hdis j hj) hyj ⟨y, rfl⟩
  refine ⟨Y, s, _, ⟨hs.comp hp, hsf.comp hf hs hp⟩, l', hY, hl', hls, hs, hsf, fun _ _ => rfl, ?_⟩
  convert hne using 4 with q
  rw [SurfaceNeck.number_subNeck hn hY (hs.comp hp) hσ (by simp) hσb hl' (fun p hp =>
    (hls p hp).mono_right (range_comp_subset_range _ _)) q,
    SurfaceNeck.places_congr _ (hex.isIn i).isPart (funext fun x => (hcs x).symm)]

end FurtherProofs.PropertyP
