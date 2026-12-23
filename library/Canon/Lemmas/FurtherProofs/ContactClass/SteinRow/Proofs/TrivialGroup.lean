/-
A class of the fibred manifold of a surgery on a binding with trivial homology.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDomain
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.RebasedPairing
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.MapTurns

/-!
# A class with trivial homology

In the wound diagram of a surgery on a binding let a generator have the canonical class at the
basepoint beside the last but one turn of the longitude.  At the basepoint beside the last turn it
has another class, whose pairing with the fibre is less by two.  On the diagram with one finger, and
with the basepoint in its tip, this class is negative on periodic domains without negative
multiplicities too, and it has no generators.  So its homology is trivial.

## Main results

* `FurtherProofs.ContactClass.holdsForGenericPath_subsingleton_homology`: no homology without
  generators.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasChernPairing_of_tip`: the pairings of the two
  classes.
* `FurtherProofs.ContactClass.BookFrame.exists_forall_subsingleton_homology`: the homology.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

section General

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Trivial homology without generators.**  A class with negative pairings on the diagram of a
frame, and with no generators there, has trivial homology on each admissible diagram, over the field
with two elements and over the integers. -/
theorem holdsForGenericPath_subsingleton_homology {g : ℕ} {H₁ H₂ : Set Y} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y}
    {F : WindingFrame S (g + 1 - 1)} {β : Fin (g + 1 - 1) → Circle → S} {w : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i)
      (fun _ => ι w) ι) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hneg : HasNegativePairings o H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i) (ι w) s)
    (hno : ∀ q, SymmetricProductSpace.mk q ∈ torus (range ∘ F.lower) ∩ torus (range ∘ β) →
      ¬ IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i) (ι w) (ι ∘ q) s)
    {D : AnalyticDiagram o} (hD : 0 < D.genus) (hadm : D.IsAdmissibleFor Flavour.hat s) :
    D.HoldsForGenericPath fun J =>
      Subsingleton (D.homology J Flavour.hat (D.spinGenerators s)) ∧
        ∀ or : D.Orientations,
          Subsingleton (D.integralHomology or J Flavour.hat (D.spinGenerators s)) := by
  obtain ⟨D₁, F', e, he, rfl, rfl, rfl, hι, hF', hl, hu, hw⟩ := exists_analyticDiagram_of_frame h
  obtain rfl := eq_of_heq hF'
  replace hu := eq_of_heq hu
  have : ConnectedSpace Y := h.isPointed.isHeegaardSplitting.connectedSpace
  have hlow : ∀ i, D₁.inclusion ∘ D₁.lower i = ι ∘ F.lower i := fun i => by
    rw [hl]
    exact funext fun u => hι _
  have hupp : ∀ i, D₁.inclusion ∘ D₁.upper i = ι ∘ β i := fun i => by
    rw [hu]
    exact funext fun u => hι _
  have hbase : D₁.inclusion D₁.basepoint = ι w := by rw [hw, hι]
  have hadm₁ : D₁.IsAdmissibleFor Flavour.hat s := by
    refine ⟨fun h => absurd h (show (-1 : ℤ) ≠ 0 by norm_num), fun _ => ?_⟩
    simp only [hlow, hupp, hbase]
    exact hneg.isWeaklyAdmissible
  have hempty : IsEmpty (D₁.spinGenerators s) := ⟨fun ⟨x, p, hpx, hp⟩ => by
    simp only [hlow, hupp, hbase] at hp
    refine hno (e.symm ∘ p) ?_ ?_
    · have key : ∀ {c : Fin (D₁.genus + 1 - 1) → Circle → S}
          {c' : Fin (D₁.genus + 1 - 1) → Circle → D₁.Surface}, c' = (fun i => e ∘ c i) →
          x.1 ∈ torus (range ∘ c') →
          SymmetricProductSpace.mk (e.symm ∘ p) ∈ torus (range ∘ c) := by
        rintro c _ rfl ⟨q, hq, hqx⟩
        obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
        refine ⟨e.symm ∘ q, fun i => ?_, (SymmetricProductSpace.mk_eq_mk_iff _ _).2
          ⟨σ, by rw [hσ, comp_assoc]⟩⟩
        obtain ⟨u, hu⟩ := hq i
        exact ⟨u, (e.symm_apply_apply _).symm.trans (congrArg e.symm hu)⟩
      exact ⟨key hl x.2.1, key hu x.2.2⟩
    · convert hp using 1
      funext i
      simp [← hι]⟩
  have hsub : ∀ {R : Type} [CommRing R]
      (U δ : Module.End R (D₁.spinGenerators s × Flavour.hat.levels →₀ R)),
      Subsingleton (polynomialHomology U δ) := fun U δ => by
    refine ⟨fun v w => ?_⟩
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact congrArg _ (Subtype.ext (Subsingleton.elim
      (α := D₁.spinGenerators s × Flavour.hat.levels →₀ _) v w))
  induction s using Quotient.ind with
  | _ u =>
    obtain ⟨-, -, P, hP, -, hD₁⟩ := (exists_linearEquiv_homology_of_diffeomorph_proved Y Y o o
      (Diffeomorph.refl (𝓡 3) Y ∞) (Manifold.Orientation.preserves_diffeomorph_refl o) u.1 u.2 u.1
      u.2 (fun q => by simp [mfderiv_id]; rfl) _ rfl _ rfl Flavour.hat).2 D hD hadm
    obtain ⟨_, -, P₁, -, ⟨J₁, hJ₁⟩, hiso⟩ := hD₁ D₁ F.μ.pos hadm₁
    refine AnalyticDiagram.holdsForGenericPath_mono hP fun J hJ => ?_
    obtain ⟨⟨f⟩, hf⟩ := (hiso J J hJ hJ).2 J₁ hJ₁
    refine ⟨@Function.Injective.subsingleton _ _ f f.injective (hsub _ _), fun or => ?_⟩
    obtain ⟨f⟩ := hf or
    exact @Function.Injective.subsingleton _ _ f f.injective (hsub _ _)

end General

/-- **The change of a dual domain across the turns of the longitude.**  For a map to the circle
there is one number `-T` by which each domain dual to it changes from one turn of the returning
longitude to the next, for all numbers of fingers, and out of the tip of the longitude wound
once. -/
theorem BookFrame.IsFrame.exists_turns (hF : B.IsFrame F) {i₀ : Fin (B.number + 1)}
    {A : C(B.Surface, Circle)} (hA : IsFrameAngle F i₀ A) {θ : S.result.carrier → ℂ}
    (hθ : Continuous θ) (hθ1 : ∀ y, ‖θ y‖ = 1) :
    ∃ T : ℤ, (∀ n φ, HasChernPairing.IsDual B.lowerBody B.upperBody
          (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i) φ θ →
        ∀ j, j + 1 < n →
          φ (B.placed (F.bumpPoint n j)) - φ (B.placed (F.bumpPoint n (j + 1))) = -T) ∧
      ∀ φ, HasChernPairing.IsDual B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
          (fun i => B.placed ∘ F.wound (bumpShift 1) i) φ θ → ∀ x ∈ Ioo (F.s₀ - 2 * π) 0,
        φ (B.placed (F.bumpPoint 1 0)) - φ (B.placed (F.band F.μ (x, 1 / 2))) = -T := by
  have hπ := Real.two_pi_pos
  have hC := (hF.isComplexHeegaardDiagram (n := 1) fun h =>
    F.bumpPoint_notMem (j := 0) one_pos (Or.inl h)).complexStructure
  have hι := hC.isEmbedding
  obtain ⟨T, hT⟩ := F.exists_turns ⟨fun p => ⟨θ (B.placed p),
    mem_sphere_zero_iff_norm.2 (hθ1 _)⟩, (hθ.comp hι.continuous).subtype_mk _⟩
  have hmem : ∀ (p : B.Surface) (c : Fin (B.number + 1) → Circle → B.Surface), p ∉ circleSet c →
      B.placed p ∈ (B.lowerBody ∩ B.upperBody) \ circleSet (fun i => B.placed ∘ c i) :=
    fun p c hp => ⟨hC.range_eq.le (mem_range_self p), fun h => hp (by
      rwa [Manifold3.circleSet_comp, hι.injective.mem_set_image] at h)⟩
  have key : ∀ {n : ℕ} {φ : S.result.carrier → ℤ}, HasChernPairing.IsDual B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i) φ θ →
      ∀ {I : Set ℝ}, Convex ℝ I → (∀ i, ∀ r ∈ I, r ∉ F.level F.μ i) → ∀ p q : ℝ × ℝ, p.1 ∈ I →
      q.1 ∈ I → |p.2| < 1 → |q.2| < 1 → ∀ k : ℕ,
        p.1 - F.s₀ - bumpShift n p.2 ∈ Ioo (k * (2 * π)) ((k + 1) * (2 * π)) →
        q.1 - F.s₀ - bumpShift n q.2 ∈ Ioo ((k + 1) * (2 * π)) ((k + 2) * (2 * π)) →
        φ (B.placed (F.band F.μ p)) - φ (B.placed (F.band F.μ q)) = -T := by
    intro n φ hd I hI hfree p q hp hq hp1 hq1 k hk hl
    obtain ⟨f₁, f₂, hf₁, hf₂, e₁, e₂, ej⟩ := exists_surface_lifts hd
    refine (hT (isShift_bumpShift n) (f₁ := f₁ ∘ B.placed) (f₂ := f₂ ∘ B.placed)
      (hf₁.comp hι.continuous.continuousOn fun p hp => hmem p _ hp)
      (hf₂.comp hι.continuous.continuousOn fun p hp => hmem p _ hp)
      (fun p hp => Circle.ext (e₁ _ (hmem p _ hp))) (fun p hp => Circle.ext (e₂ _ (hmem p _ hp)))
      (P := φ ∘ B.placed) (fun p hp => ej _ ⟨(hmem p F.lower fun h => hp (Or.inl h)).1, fun h =>
        h.elim (hmem p F.lower fun h => hp (Or.inl h)).2
          (hmem p (F.wound (bumpShift n)) fun h => hp (Or.inr h)).2⟩) hI hfree hp hq hp1 hq1
      (k := k) (l := k + 1) (by exact_mod_cast hk) (by
        push_cast
        rwa [add_assoc, one_add_one_eq_two])).trans (by ring)
  have hb : ∀ {m j : ℕ}, j < m → |returnHeight m (j + 1 / 2)| < 1 ∧
      F.s₀ - F.s₀ - bumpShift m (returnHeight m (j + 1 / 2)) ∈
        Ioo (j * (2 * π)) ((j + 1) * (2 * π)) := fun {m j} hj => by
    obtain ⟨ht, hv⟩ := WindingFrame.bumpPoint_height hj
    refine ⟨abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) ht.1, by linarith [ht.2]⟩, ?_⟩
    rw [bumpShift, hv]
    constructor <;> nlinarith
  refine ⟨T, fun n φ hd j hj => ?_, fun φ hd x hx => ?_⟩
  · refine key hd (convex_singleton F.s₀) (fun i r hr hl => F.radius_notMem i 0 (by
      rw [mem_singleton_iff] at hr
      simpa [hr] using hl)) _ _ (mem_singleton _) (mem_singleton _) (hb (by omega)).1 (hb hj).1 j
      (hb (by omega)).2 ?_
    have := (hb hj).2
    push_cast at this ⊢
    rwa [add_assoc (j : ℝ) 1 1, one_add_one_eq_two] at this
  · have := hA.s₀_mem
    rw [← (F.isBand F.μ).periodic x]
    refine key hd (convex_Ico F.s₀ (2 * π)) (fun i r hr hl => ?_) _ _ (left_mem_Ico.2 this.2)
      ⟨sub_le_iff_le_add.1 hx.1.le, sub_neg.1
          (sub_lt_iff_lt_add.2 (add_lt_add_of_lt_of_le hx.2 le_rfl))⟩
          (hb one_pos).1 (by norm_num [abs_lt]) 0
      (hb one_pos).2 ?_
    · rcases hr.1.eq_or_lt with rfl | h1
      · exact F.radius_notMem i 0 (by simpa using hl)
      · refine hA.notMem_level i (r + (-1 : ℤ) * (2 * π)) ⟨?_, ?_⟩ ((F.level_add_mul (-1)).2 hl) <;>
          push_cast <;> linarith [hr.2]
    · rw [bumpShift, bumpTurns_half]
      push_cast
      exact ⟨by linarith [hx.1], by linarith [hx.2, this.1]⟩

/-- **The pairings of two classes of one generator.**  Let a generator of the diagram with `n`
fingers have the classes `s` and `s'` at the basepoints beside the last turn of the longitude and
beside the last but one.  On the diagram with one finger their pairings with a domain differ by
twice its change out of the tip of the longitude. -/
theorem BookFrame.IsFrame.hasChernPairing_of_tip (hF : B.IsFrame F) {i₀ : Fin (B.number + 1)}
    {A : C(B.Surface, Circle)} (hA : IsFrameAngle F i₀ A) {n : ℕ} (hn : 2 ≤ n)
    {p : Fin (B.number + 1) → B.Surface}
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ F.lower) ∩
      torus (range ∘ F.wound (bumpShift n)))
    {s s' : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 0)) (B.placed ∘ p) s)
    (hs' : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 1)) (B.placed ∘ p) s')
    {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0) {φ : S.result.carrier → ℤ} {k : ℤ}
    (hk : HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i) φ s k) :
    HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i) φ s'
      (k + 2 * (φ (B.placed (F.bumpPoint 1 0)) - φ (B.placed (F.band F.μ (x, 1 / 2))))) := by
  have hD : ∀ {n j : ℕ}, j < n → _ := fun {n j} hj => hF.isComplexHeegaardDiagram (n := n)
    fun h => F.bumpPoint_notMem (j := j) hj (Or.inl h)
  have : ConnectedSpace S.result.carrier :=
    (hD one_pos).isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hd, -⟩ := id hk
  obtain ⟨K, hK⟩ := exists_forall_hasChernPairing (-S.result.orientation) hθ hθ1 s
  obtain ⟨K', hK'⟩ := exists_forall_hasChernPairing (-S.result.orientation) hθ hθ1 s'
  obtain rfl := hasChernPairing_unique (hD one_pos).isPointed hk (hK hd)
  obtain ⟨T, hT, hT'⟩ := hF.exists_turns hA hθ.continuous hθ1
  -- the dual domain of the diagram with `n` fingers
  have h0 := hD (n := n) (j := 0) (by omega)
  obtain ⟨ψ, -, hψ⟩ := Orientation.exists_isPeriodicDomain_isDual (-S.result.orientation)
    h0.isPointed ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (hθ1 y)⟩,
      hθ.continuous.subtype_mk _⟩
  have h1 := hasChernPairing_unique h0.isPointed (hK' hψ) (hasChernPairing_rebase h0
    (hD (n := n) (j := 1) (by omega)) hp hs hs' (hK hψ))
  rw [hT n ψ hψ 0 (by omega)] at h1
  rw [hT' φ hd x hx, ← h1]
  exact hK' hd

/-- **A class with trivial homology.**  Let the frame have tips of sufficiently many fingers, and
let a generator of the diagram with `n` fingers have the canonical class at the basepoint beside the
last but one turn of the longitude.  Then its class `s` at the basepoint beside the last turn has
trivial homology. -/
theorem BookFrame.exists_forall_subsingleton_homology (B : BookFrame S)
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F, B.IsFrame F → HasTipsBeside F (Fin.last B.number) N →
      ∀ n, 2 ≤ n → ∀ p, SymmetricProductSpace.mk p ∈ torus (range ∘ F.lower) ∩
          torus (range ∘ F.wound (bumpShift n)) →
        IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
          (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 1))
          (B.placed ∘ p) S.canonicalClass →
        ∀ s, IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
          (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 0))
          (B.placed ∘ p) s →
        ∀ D : AnalyticDiagram (-S.result.orientation), 0 < D.genus →
          D.IsAdmissibleFor Flavour.hat s → D.HoldsForGenericPath fun J =>
            Subsingleton (D.homology J Flavour.hat (D.spinGenerators s)) ∧
              ∀ or : D.Orientations,
                Subsingleton (D.integralHomology or J Flavour.hat (D.spinGenerators s)) := by
  obtain ⟨A, c, hAρ, hAc⟩ := B.exists_angle hρ
  obtain ⟨N₀, hN₀⟩ := B.exists_forall_hasNegativePairings_canonicalClass hρ hg
  refine ⟨N₀, fun N hN F hF htips n hn p hp hcan s hs D hD hadm => ?_⟩
  have hA := (hAc F hF).1
  obtain ⟨x, hx⟩ : (Ioo (F.s₀ - 2 * π) 0).Nonempty := nonempty_Ioo.2 (by linarith [hA.s₀_mem.2])
  have hneg := hN₀ N hN F hF htips x hx
  have h1 := hF.isComplexHeegaardDiagram (hA.tip_notMem hx)
  have hC := h1.complexStructure
  have hpair := fun φ k => hF.hasChernPairing_of_tip (φ := φ) (k := k) hA hn hp hs hcan hx
  refine holdsForGenericPath_subsingleton_homology h1 (fun φ hφ hpos k hk hc => hneg φ hφ hpos _ ?_
    (hpair φ k hc)) (fun q hq hqs => ?_) hD hadm
  -- negative pairings of the class
  · have h2 : φ (B.placed (F.band F.μ (x, 1 / 2))) = 0 := hφ.2.1 _ rfl
    have h3 := hpos (B.placed (F.bumpPoint 1 0)) ⟨hC.range_eq.le (mem_range_self _), fun h =>
      F.bumpPoint_notMem (j := 0) one_pos (.inl (by
        rwa [circleSet_comp, circleSet_comp, ← image_union,
          hC.isEmbedding.injective.mem_set_image] at h))⟩
    omega
  -- no generators of the class
  · obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
    obtain ⟨b, f, hf⟩ := hσ.exists_isFibreFunction hA (isShift_bumpShift 1) fun t ht =>
      bumpShift_eq_zero 1 ht
    obtain ⟨q', hq', hqq⟩ := hq.2
    choose τ hτ using hq'
    obtain rfl : (fun j => F.wound (bumpShift 1) j (τ j)) = q' := funext hτ
    obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hqq
    obtain ⟨k, hk, hkc⟩ := hF.exists_le_hasChernPairing hρ hA hAρ hf (hA.tip_notMem hx)
      (mk_mem_torus_iff.1 (hqq ▸ hq.1)) (s := s) (by
        have h2 : (B.placed ∘ q) ∘ e.symm = fun j => B.placed (F.wound (bumpShift 1) j (τ j)) :=
          funext fun j => by simp [he]
        exact h2 ▸ SpinClass.isGeneratorSpinClass_comp_perm e.symm hqs)
    have h2 := hasChernPairing_unique h1.isPointed (hpair _ k hkc)
      (hF.hasChernPairing_fibre_canonicalClass hA hAρ hf (hA.tip_notMem hx))
    rw [hC.isEmbedding.injective.extend_apply, hC.isEmbedding.injective.extend_apply,
      hf.apply_bumpPoint hA one_pos, hf.apply_tip hA hx] at h2
    rw [hf.apply_tip hA hx] at hk
    push_cast at h2 hk
    omega

end FurtherProofs.ContactClass

end
