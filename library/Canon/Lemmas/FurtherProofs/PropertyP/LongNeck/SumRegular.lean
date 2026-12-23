/-
Disjoint unions of halves with data in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumLimits
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Solutions on disjoint unions of halves

Let finitely many halves have perturbations and insertions in general position.  Then the data on
their disjoint union are in general position, too.  The solutions with insertions of the smallest
index on the union are the families of such solutions on the parts.

## Main definition

* `FurtherProofs.PropertyP.Piece.sigmaPair`: connections and points on a disjoint union.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.isSolutionSystem`: the solutions on the union.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isRegularData`: data in general position.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Pair

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} (hb : Bijective fun p : Σ a, M a => j p.1 p.2) {ι : α → Type*} {ι' : Type*}
  (f : (Σ a, ι a) ≃ ι')

/-- The form and the points on a disjoint union which are given on the parts. -/
def Piece.sigmaPair (w : ∀ a, (Fin 4 → M a → ℍ[ℝ]) × (ι a → M a)) :
    (Fin 4 → X → ℍ[ℝ]) × (ι' → X) :=
  (fun i => sigmaElim hb fun a => (w a).1 i,
    fun n => j (f.symm n).1 ((w (f.symm n).1).2 (f.symm n).2))

theorem Piece.sigmaPair_fst (w : ∀ a, (Fin 4 → M a → ℍ[ℝ]) × (ι a → M a)) (a : α) :
    (fun i x => (sigmaPair hb f w).1 i (j a x)) = (w a).1 :=
  funext₂ fun i x => sigmaElim_apply hb (fun a => (w a).1 i) a x

theorem Piece.sigmaPair_snd (w : ∀ a, (Fin 4 → M a → ℍ[ℝ]) × (ι a → M a)) (a : α) (n : ι a) :
    (sigmaPair hb f w).2 (f ⟨a, n⟩) = j a ((w a).2 n) :=
  congrArg (fun p : Σ a, ι a => j p.1 ((w p.1).2 p.2)) (f.symm_apply_apply ⟨a, n⟩)

theorem Piece.sigmaPair_injective (hj : ∀ a, Injective (j a)) :
    Injective (sigmaPair hb f) := fun v w h => funext fun a => Prod.ext (by
  rw [← sigmaPair_fst hb f v a, h, sigmaPair_fst]) (funext fun n => hj a (by
  rw [← sigmaPair_snd hb f v a n, h, sigmaPair_snd]))

end Pair

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}

namespace TwistedHalf.IsSum

variable (h : L.IsSum M φ j)

include h

section General

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [∀ a, IsManifold J ∞ (K a)] [Fintype α]
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {κ : α → Type*} {x : ∀ a, κ a → Fin 3 → K a → ℍ[ℝ]} {X : (∀ a, κ a) → Fin 3 → N → ℍ[ℝ]}
  (hX : ∀ k a i y, X k i (φ a y) = x a (k a) i y) {m : ∀ a, κ a → ℝ} {u : α → ℝ}
  {ι : α → Type*} {ι' : Type*} {i : (Σ a, ι a) ≃ ι'} {ϑ : Type} [Fintype ϑ]
  {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (ι a) ϑ ℂ}
  {C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ} (hP : P.IsSum Q j) (hC : C'.IsSum C i j)
  (hCr : ∀ a n k, ((C a).path n k).RunsIn ((C a).region n))

include hX hP hC hCr

/-- **Solutions with insertions** on a disjoint union, with the given points on the parts. -/
theorem mem_insertionsToward_iff (hQ : ∀ a, (C a).IsAdmissible (Q a)) {k : ∀ a, κ a}
    {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι' → L.toPiece)} {p : ∀ a, ι a → (M a).toPiece}
    (hp : ∀ a n, z.2 (i ⟨a, n⟩) = j a (p a n)) {r : ℝ} :
    z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C' (X k) r ↔
      charge L.toPiece.isLocalFrameOn z.1 = r ∧ ∀ a, (fun i x => z.1 i (j a x), p a) ∈
        insertionsToward (M a).toPiece.isLocalFrameOn (Q a) (he a) (B a) (M a).neck (C a)
          (x a (k a)) (charge (M a).toPiece.isLocalFrameOn fun i x => z.1 i (j a x)) := by
  have hd : ∀ a n, z.2 (i ⟨a, n⟩) ∈ C'.domain (i ⟨a, n⟩) ↔ p a n ∈ (C a).domain n := fun a n => by
    rw [(hC.isImage a).domain_eq, hp]
    exact (h.isEmbedding a).injective.mem_set_image
  have hv : ∀ a n, p a n ∈ (C a).domain n → C'.value pairTwist z.1 z.2 (i ⟨a, n⟩) =
      (C a).value pairTwist (fun i x => z.1 i (j a x)) (p a) n := fun a n hn =>
    (hC.isImage a).value_eq (hQ a).isTransportWeight (hCr a) (fun _ _ _ => rfl)
      ((hQ a).domain_subset n hn) (hp a n)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h7 := fun a n => (hd a n).1 (h5 _)
    exact ⟨h4, fun a => ⟨(hP.isSolution_iff h.isEmbedding h.bijective).1 h1 a,
      h2.imp fun r hr i x => hr i _, (h.isAsymptotic_iff h1.isConnection (hX k)).1 h3 a, rfl, h7 a,
      funext fun n => (hv a n (h7 a n)).symm.trans (congrFun h6 _)⟩⟩
  · rintro ⟨h1, h2⟩
    have h3 := (hP.isSolution_iff h.isEmbedding h.bijective).2 fun a => (h2 a).1
    choose r hr using fun a => (h2 a).2.1
    obtain ⟨s, hs⟩ := (finite_range r).bddAbove
    refine ⟨h3, ⟨s, fun i y => ?_⟩, (h.isAsymptotic_iff h3.isConnection (hX k)).2 fun a =>
      (h2 a).2.2.1, h1, fun n => ?_, funext fun n => ?_⟩
    · obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma h.bijective y
      exact (hr a i x).trans (hs ⟨a, rfl⟩)
    · obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
      exact (hd a n).2 ((h2 a).2.2.2.2.1 n)
    · obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
      exact (hv a n ((h2 a).2.2.2.2.1 n)).trans (congrFun (h2 a).2.2.2.2.2 n)

variable [∀ a, Fintype (ι a)]

/-- **Data in general position** on a disjoint union. -/
theorem isGenericHalf (hC' : C'.IsAdmissible P)
    (hQ : ∀ a, IsGenericHalf (M a).toPiece.isLocalFrameOn (Q a) (he a) (x a) (B a) (M a).neck (C a)
      (m a) (u a)) :
    IsGenericHalf L.toPiece.isLocalFrameOn P hf X A L.neck C' (fun k => ∑ a, m a (k a))
      (∑ a, u a) where
  isAdmissible := hC'
  isCompact n := by
    obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
    have h1 := fun x hx => (hC.isImage a).place_eq n (x := x)
      ((hQ a).isAdmissible.domain_subset n hx)
    have h2 : {z | z ∈ C'.domain (i ⟨a, n⟩) ∧ C'.place (i ⟨a, n⟩) z = 0} =
        j a '' {x | x ∈ (C a).domain n ∧ (C a).place n x = 0} := by
      rw [(hC.isImage a).domain_eq]
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        exact ⟨x, ⟨hx, (h1 x hx).symm.trans hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (h1 x hx).trans hx0⟩
    rw [h2]
    exact ((hQ a).isCompact n).image (h.isEmbedding a).contMDiff.continuous
  ncard_lt z := by
    obtain ⟨a, z, rfl⟩ := Piece.exists_eq_of_sigma h.bijective z
    have h1 : {n | ∃ g : Fin 2 → ℤˣ, g • j a z ∈ C'.region n} =
        (fun n => i ⟨a, n⟩) '' {n | ∃ g : Fin 2 → ℤˣ, g • z ∈ (C a).region n} := by
      ext n
      obtain ⟨⟨a', n⟩, rfl⟩ := i.surjective n
      constructor
      · rintro ⟨g, hg⟩
        rw [(hC.isImage a').region_eq, ← (h.isEmbedding a).map_smul] at hg
        obtain ⟨y, hy, hyz⟩ := hg
        obtain rfl := Piece.eq_of_sigma_eq h.bijective hyz
        obtain rfl := (h.isEmbedding _).injective hyz
        exact ⟨n, ⟨g, hy⟩, rfl⟩
      · rintro ⟨n', ⟨g, hg⟩, hn⟩
        obtain ⟨rfl, hn⟩ := Sigma.mk.inj (i.injective hn)
        obtain rfl := eq_of_heq hn
        refine ⟨g, ?_⟩
        rw [(hC.isImage a).region_eq, ← (h.isEmbedding a).map_smul]
        exact ⟨_, hg, rfl⟩
    rw [h1, ncard_image_of_injective _ fun n n' hn => by
      simpa using i.injective hn]
    exact (hQ a).ncard_lt z
  two_mul_card_le {k D T y} hD hDb hDk hT := by
    classical
    let T' : ∀ a, Finset (ι a) := fun a => {n | i ⟨a, n⟩ ∈ T}
    have hT' : T.card = ∑ a, (T' a).card := by
      rw [← Finset.card_sigma, ← Finset.card_map i.toEmbedding]
      congr 1
      ext n
      obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
      simp [T']
    have hy : ∀ a n, ∃ x, i ⟨a, n⟩ ∈ T → x ∈ (C a).domain n ∧ y (i ⟨a, n⟩) = j a x := fun a n => by
      by_cases hn : i ⟨a, n⟩ ∈ T
      · have h1 := (hT _ hn).1
        rw [(hC.isImage a).domain_eq] at h1
        obtain ⟨x, hx, hxy⟩ := h1
        exact ⟨x, fun _ => ⟨hx, hxy.symm⟩⟩
      · exact ⟨(C a).base n, fun h => (hn h).elim⟩
    choose p hp using hy
    have key : ∀ a, 2 * ((T' a).card : ℝ) ≤ 2 * charge (M a).toPiece.isLocalFrameOn
        (fun i x => D i (j a x)) + m a (k a) - u a := fun a => by
      refine (hQ a).two_mul_card_le ((hP.isSolution_iff h.isEmbedding h.bijective).1 hD a)
        (hDb.imp fun r hr i x => hr i _)
        ((h.isAsymptotic_iff hD.isConnection (hX k)).1 hDk a) (y := p a) fun n hn => ?_
      have hn' : i ⟨a, n⟩ ∈ T := by simpa [T'] using hn
      refine ⟨(hp a n hn').1, ?_⟩
      rw [← (hC.isImage a).value_eq (hQ a).isAdmissible.isTransportWeight (hCr a)
        (fun z _ l => rfl) ((hQ a).isAdmissible.domain_subset n (hp a n hn').1) (hp a n hn').2]
      exact (hT _ hn').2
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Piece.charge_eq_sum_sigma h.isEmbedding h.bijective hD.isConnection hD.integrable] at h1
    rw [hT']
    exact_mod_cast h1

variable [Fintype ι']

/-- **The smallest index on a disjoint union** is the smallest index on every part. -/
theorem exists_mem_insertionsToward
    (hQ : ∀ a, IsGenericHalf (M a).toPiece.isLocalFrameOn (Q a) (he a) (x a) (B a) (M a).neck (C a)
      (m a) (u a)) {k : ∀ a, κ a} {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι' → L.toPiece)} {r : ℝ}
    (hr : 2 * r + ∑ a, m a (k a) - ∑ a, u a = 2 * (Fintype.card ι' : ℝ))
    (hz : z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C' (X k) r) :
    ∃ p : ∀ a, ι a → (M a).toPiece, (∀ a n, z.2 (i ⟨a, n⟩) = j a (p a n)) ∧
      ∀ a s, 2 * s + m a (k a) - u a = 2 * (Fintype.card (ι a) : ℝ) →
        (fun i x => z.1 i (j a x), p a) ∈ insertionsToward (M a).toPiece.isLocalFrameOn (Q a) (he a)
          (B a) (M a).neck (C a) (x a (k a)) s := by
  have h1 : ∀ a n, ∃ x, z.2 (i ⟨a, n⟩) = j a x := fun a n => by
    have h1 := hz.2.2.2.2.1 (i ⟨a, n⟩)
    rw [(hC.isImage a).domain_eq] at h1
    obtain ⟨x, -, hx⟩ := h1
    exact ⟨x, hx.symm⟩
  choose p hp using h1
  obtain ⟨h1, h2⟩ := (h.mem_insertionsToward_iff hX hP hC hCr (he := he)
    (fun a => (hQ a).isAdmissible) hp).1 hz
  have h3 : ∀ a ∈ Finset.univ, 2 * (Fintype.card (ι a) : ℝ) ≤
      2 * charge (M a).toPiece.isLocalFrameOn (fun i x => z.1 i (j a x)) + m a (k a) - u a :=
    fun a _ => (hQ a).two_mul_card_le (K := Finset.univ) (h2 a).1 (h2 a).2.1 (h2 a).2.2.1
      fun n _ => ⟨(h2 a).2.2.2.2.1 n, congrFun (h2 a).2.2.2.2.2 n⟩
  have h4 := (Finset.sum_eq_sum_iff_of_le h3).1 (by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Piece.charge_eq_sum_sigma h.isEmbedding h.bijective hz.1.isConnection hz.1.integrable, h1,
      hr, ← Fintype.card_congr i, Fintype.card_sigma]
    push_cast
    rfl)
  refine ⟨p, hp, fun a s hs => ?_⟩
  have h5 : s = charge (M a).toPiece.isLocalFrameOn fun i x => z.1 i (j a x) := by
    linarith [h4 a (Finset.mem_univ a)]
  exact h5 ▸ h2 a

open scoped Classical in
/-- **Representatives of the solutions on a disjoint union** are the families of representatives on
the parts. -/
theorem isSolutionSystem
    (hQ : ∀ a, IsGenericHalf (M a).toPiece.isLocalFrameOn (Q a) (he a) (x a) (B a) (M a).neck (C a)
      (m a) (u a)) {F : ∀ a, κ a → Finset ((Fin 4 → (M a).toPiece → ℍ[ℝ]) × (ι a → (M a).toPiece))}
    (hF : ∀ a, (M a).IsSolutionSystem (he a) (x a) (m a) (u a) (Q a) (C a) (F a)) :
    L.IsSolutionSystem hf X (fun k => ∑ a, m a (k a)) (∑ a, u a) P C' fun k =>
      (Fintype.piFinset fun a => F a (k a)).image (Piece.sigmaPair h.bijective i) := by
  intro k r hr
  let s : α → ℝ := fun a => (2 * (Fintype.card (ι a) : ℝ) + u a - m a (k a)) / 2
  have hs : ∀ a, 2 * s a + m a (k a) - u a = 2 * (Fintype.card (ι a) : ℝ) := fun a => by
    ring
  have hF' := fun a => hF a (k a) (s a) (hs a)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    have h1 := fun a => (hF' a).1 _ (Fintype.mem_piFinset.1 hw a)
    have h2 := Piece.sigmaPair_fst h.bijective i w
    have h3 : IsSolution L.toPiece.isLocalFrameOn P (Piece.sigmaPair h.bijective i w).1 :=
      (hP.isSolution_iff h.isEmbedding h.bijective).2 fun a => (h2 a).symm ▸ (h1 a).1
    refine (h.mem_insertionsToward_iff hX hP hC hCr (he := he) (fun a => (hQ a).isAdmissible)
      (Piece.sigmaPair_snd h.bijective i w)).2 ⟨?_, fun a => ?_⟩
    · rw [Piece.charge_eq_sum_sigma h.isEmbedding h.bijective h3.isConnection h3.integrable]
      have h5 : ∀ a, charge (M a).toPiece.isLocalFrameOn
          (fun n x => (Piece.sigmaPair h.bijective i w).1 n (j a x)) = s a := fun a => by
        rw [h2, (h1 a).2.2.2.1]
      rw [Finset.sum_congr rfl fun a _ => h5 a]
      have h4 : (Fintype.card ι' : ℝ) = ∑ a, (Fintype.card (ι a) : ℝ) := by
        rw [← Fintype.card_congr i, Fintype.card_sigma]
        push_cast
        rfl
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h4]
      linarith
    · rw [h2, (h1 a).2.2.2.1]
      exact h1 a
  · obtain ⟨p, hp, h1⟩ := h.exists_mem_insertionsToward hX hP hC hCr hQ hr hz
    choose w hw hw' using fun a => (hF' a).2 _ (h1 a _ (hs a))
    refine ⟨Piece.sigmaPair h.bijective i w, ⟨Finset.mem_image_of_mem _
      (Fintype.mem_piFinset.2 fun a => (hw a).1),
      (Piece.isGaugeEquivalent_sigma_iff h.isEmbedding h.bijective).2 fun a => ?_,
      funext fun n => ?_⟩, ?_⟩
    · rw [Piece.sigmaPair_fst h.bijective i w a]
      exact (hw a).2.1
    · obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
      rw [hp, Piece.sigmaPair_snd]
      exact congrArg (j a) (congrFun (hw a).2.2 n)
    · rintro _ ⟨hv, hv1, hv2⟩
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv
      rw [Fintype.mem_piFinset] at hv'
      refine congrArg _ (funext fun a => hw' a _ ⟨hv' a, ?_, funext fun n => ?_⟩)
      · rw [← Piece.sigmaPair_fst h.bijective i v]
        exact (Piece.isGaugeEquivalent_sigma_iff h.isEmbedding h.bijective).1 hv1 a
      · refine (h.isEmbedding a).injective ?_
        rw [← hp, hv2, Piece.sigmaPair_snd]

end General

section Regular

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)] [Fintype α] [∀ a, MeasurableSpace (M a).toPiece]
  [∀ a, BorelSpace (M a).toPiece] [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {S : SliceTerm hf pairTwist} {R : ∀ a, SliceTerm (he a) pairTwist}
  (hS : ∀ a D i y, S.toFun D i (φ a y) = (R a).toFun (fun i y => D i (φ a y)) i y)
  (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
    (R a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
  {κ : α → Type*} {x : ∀ a, κ a → Fin 3 → K a → ℍ[ℝ]} {X : (∀ a, κ a) → Fin 3 → N → ℍ[ℝ]}
  (hX : ∀ k a i y, X k i (φ a y) = x a (k a) i y) {m : ∀ a, κ a → ℝ} {u : α → ℝ} {ϑ : Type}
  [Fintype ϑ] {V : ∀ a, Set (K a)} {l : ∀ a, List (Place (M a).toPiece)}
  {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l a).length) ϑ ℂ}

include hS hS' hX

open scoped Classical in
/-- **Data in general position on a disjoint union of halves**, and representatives of the
solutions. -/
theorem exists_isRegularData
    (hQ : ∀ a, (M a).IsRegularData (R a) (V a) (x a) (m a) (u a) (l a) (Q a) (C a))
    {l' : List (Place L.toPiece)} {i : (Σ a, Fin (l a).length) ≃ Fin l'.length}
    (hl : ∀ a n, ((l a).get n).IsImage (j a) (l'.get (i ⟨a, n⟩))) :
    ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ), P.IsSum Q j ∧
      C'.IsSum C i j ∧
      L.IsRegularData S (⋃ a, φ a '' V a) X (fun k => ∑ a, m a (k a)) (∑ a, u a) l' P C' ∧
      ∀ F : ∀ a, κ a → Finset ((Fin 4 → (M a).toPiece → ℍ[ℝ]) × (Fin (l a).length → (M a).toPiece)),
        (∀ a, (M a).IsSolutionSystem (he a) (x a) (m a) (u a) (Q a) (C a) (F a)) →
          L.IsSolutionSystem hf X (fun k => ∑ a, m a (k a)) (∑ a, u a) P C' fun k =>
            (Fintype.piFinset fun a => F a (k a)).image (Piece.sigmaPair h.bijective i) := by
  obtain ⟨P, hP⟩ := Piece.exists_sigma_perturbation h.isEmbedding h.bijective Q
  obtain ⟨C', hC, hC'⟩ := Piece.exists_sigma_insertions h.isEmbedding h.bijective hP
    (fun a => (hQ a).isCountData.isAdmissible) i
  have hCr := fun a => (hQ a).isCountData.runsIn
  refine ⟨P, C', hP, hC,
    ⟨h.isCountData hS hS' hP hl (fun a => (hQ a).isCountData) hC hC',
      h.isGenericHalf hX hP hC hCr hC' fun a => (hQ a).isGenericHalf, fun {k r z} hr hz => ?_⟩,
    fun F hF => h.isSolutionSystem hX hP hC hCr (fun a => (hQ a).isGenericHalf) hF⟩
  obtain ⟨p, hp, h1⟩ := h.exists_mem_insertionsToward hX hP hC hCr
    (fun a => (hQ a).isGenericHalf) (by simpa using hr) hz
  have h2 := fun a => h1 a ((2 * ((l a).length : ℝ) + u a - m a (k a)) / 2) (by
    rw [Fintype.card_fin]
    ring)
  exact isRegularInsertion_of_sigma h.isEmbedding h.bijective hP hC hC'
    (fun a => (hQ a).isCountData.isAdmissible) hz.1.isConnection
    (fun a n => (hQ a).isCountData.isAdmissible.domain_subset n ((h2 a).2.2.2.2.1 n)) hp
    fun a => (hQ a).isRegularInsertion (by ring) (h2 a)

end Regular

end TwistedHalf.IsSum

end FurtherProofs.PropertyP
