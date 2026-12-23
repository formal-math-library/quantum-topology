/-
Halves with solutions whose ends have labels.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedNet

/-!
# Nets of halves

Let the slices of finitely many halves with solutions be copies of a three-manifold `N` with labels.
Then the disjoint union of these halves is a half whose slices are the copies of `N` for all labels.

## Main definitions

* `FurtherProofs.PropertyP.LabelledHalf`: a half with labels.
* `FurtherProofs.PropertyP.LabelledHalf.labels m`: all labels of the halves in `m`.
* `FurtherProofs.PropertyP.SolvedHalf.IsNet L m i`: the half `L` is the disjoint union of the
  halves in `m`.

## Main results

* `FurtherProofs.PropertyP.SolvedHalf.exists_isNet`: disjoint unions exist.
* `FurtherProofs.PropertyP.SolvedHalf.IsNet.hasSign`: the sign of the union of two nets which are
  glued in groups.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K Λ Λ' E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace K] [ChartedSpace H' K] [MulAction (Fin 2 → ℤˣ) K]

variable (ϑ N Λ J) in
/-- A half with a solution, whose slices are copies of the three-manifold `N` with labels. -/
structure LabelledHalf where
  /-- The slices. -/
  slices : Type
  [topologicalSpace : TopologicalSpace slices]
  [chartedSpace : ChartedSpace H' slices]
  [mulAction : MulAction (Fin 2 → ℤˣ) slices]
  /-- The frame of the slices. -/
  frame : Fin 3 → (y : slices) → TangentSpace J y
  /-- The position of the frame on the slices. -/
  turn : slices → Matrix (Fin 4) (Fin 4) ℝ
  /-- The complex structure on the slices. -/
  field : slices → ℍ[ℝ]
  /-- The half. -/
  half : SolvedHalf ϑ frame turn field
  /-- The ends. -/
  ends : Type
  [fintype : Fintype ends]
  /-- The slices of an end. -/
  copy : ends → N → slices
  /-- The label of an end. -/
  label : ends → Λ

/-- Families with the same members. -/
private theorem exists_equiv_of_map_eq {α β X : Type*} [Fintype α] [Fintype β] {p : α → X}
    {q : β → X} (h : Finset.univ.val.map p = Finset.univ.val.map q) :
    ∃ e : β ≃ α, ∀ b, p (e b) = q b := by
  classical
  have h1 : ∀ x, Fintype.card {b // q b = x} = Fintype.card {a // p a = x} := fun x => by
    have h2 := congrArg (Multiset.count x) h
    rw [Multiset.count_map, Multiset.count_map] at h2
    simp only [Fintype.card_subtype, eq_comm (b := x)]
    exact h2.symm
  exact ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (h1 x), Equiv.ofFiberEquiv_map _⟩

/-- A family as a sum. -/
private theorem map_eq_sum {α X : Type*} [Fintype α] (f : α → X) :
    Finset.univ.val.map f = ∑ a, ({f a} : Multiset X) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

/-- A family of families as one family. -/
private theorem sum_map_eq {α X : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p : ∀ a, β a → X) :
    ∑ a, Finset.univ.val.map (p a) = Finset.univ.val.map fun x : Σ a, β a => p x.1 x.2 := by
  simp only [map_eq_sum, Fintype.sum_sigma]

namespace LabelledHalf

instance instTopologicalSpace (p : LabelledHalf ϑ N Λ J) : TopologicalSpace p.slices :=
  p.topologicalSpace

instance instChartedSpace (p : LabelledHalf ϑ N Λ J) : ChartedSpace H' p.slices := p.chartedSpace

instance instMulAction (p : LabelledHalf ϑ N Λ J) : MulAction (Fin 2 → ℤˣ) p.slices := p.mulAction

instance instFintype (p : LabelledHalf ϑ N Λ J) : Fintype p.ends := p.fintype

/-- New labels. -/
def map (u : Λ → Λ') (p : LabelledHalf ϑ N Λ J) : LabelledHalf ϑ N Λ' J :=
  { p with label := fun x => u (p.label x) }

/-- The labels of all ends. -/
def labels (m : Multiset (LabelledHalf ϑ N Λ J)) : Multiset Λ :=
  m.bind fun p => Finset.univ.val.map p.label

theorem mem_labels {m : Multiset (LabelledHalf ϑ N Λ J)} {l : Λ} :
    l ∈ labels m ↔ ∃ p ∈ m, ∃ x, p.label x = l := by
  simp [labels]

theorem labels_add (m n : Multiset (LabelledHalf ϑ N Λ J)) :
    labels (m + n) = labels m + labels n :=
  Multiset.add_bind _ _ _

theorem labels_map (u : Λ → Λ') (m : Multiset (LabelledHalf ϑ N Λ J)) :
    labels (m.map (map u)) = (labels m).map u := by
  rw [labels, labels, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun p _ => (Multiset.map_map u p.label _).symm

/-- The labels of a family of halves. -/
private theorem labels_univ {α : Type*} [Fintype α] (p : α → LabelledHalf ϑ N Λ J) :
    labels (Finset.univ.val.map p) =
      Finset.univ.val.map fun x : Σ a, (p a).ends => (p x.1).label x.2 := by
  rw [labels, Multiset.bind_map, ← sum_map_eq fun a => (p a).label]
  rfl

end LabelledHalf

variable {F F' : Fin 3 → (y : K) → TangentSpace J y} {A A' : K → Matrix (Fin 4) (Fin 4) ℝ}
  {c : K → ℍ[ℝ]}

/-- The half `L` is the disjoint union of the halves in `m`, and `i l` is the part of its slices
with the label `l`. -/
def SolvedHalf.IsNet (L : SolvedHalf ϑ F A c) (m : Multiset (LabelledHalf ϑ N Λ J))
    (i : Λ → N → K) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (p : α → LabelledHalf ϑ N Λ J) (φ : ∀ a, (p a).slices → K)
    (j : ∀ a, (p a).half.toPiece → L.toPiece) (g : _), Finset.univ.val.map p = m ∧
      L.IsSum (fun a => (p a).half) φ j g ∧ ∀ a x y, φ a ((p a).copy x y) = i ((p a).label x) y

/-- The halves in any order. -/
theorem SolvedHalf.IsNet.exists_isSum {L : SolvedHalf ϑ F A c} {i : Λ → N → K} {α : Type}
    [Fintype α] {p : α → LabelledHalf ϑ N Λ J} (h : L.IsNet (Finset.univ.val.map p) i) :
    ∃ (φ : ∀ a, (p a).slices → K) (j : ∀ a, (p a).half.toPiece → L.toPiece) (g : _),
      L.IsSum (fun a => (p a).half) φ j g ∧
        ∀ a x y, φ a ((p a).copy x y) = i ((p a).label x) y := by
  obtain ⟨β, _, q, φ, j, g, hq, h, hi⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq hq
  obtain rfl : p = fun a => q (e a) := funext fun a => (he a).symm
  have h1 := h.isSum
  exact ⟨fun a => φ (e a), fun a => j (e a), (Equiv.sigmaCongrLeft e).trans g,
    ⟨⟨fun a => h1.isFrameEmbedding _, fun a => h1.isEmbedding _,
      h1.bijective.comp (Equiv.sigmaCongrLeft e).bijective, fun a => h1.time_eq _,
      fun a => h1.neckTime_eq _, fun a => h1.complexField_eq _, fun a => h1.neck_eq _⟩,
    ⟨fun a => h.perturbation.toFun_eq _, fun a => h.perturbation.deriv_eq _,
      fun a => h.perturbation.majorant_eq _, h.perturbation.support_eq.trans
        (e.surjective.iUnion_comp _).symm, h.perturbation.bound_eq.trans (e.sum_comp _).symm,
      h.perturbation.majorant_bound_eq.trans (e.sum_comp _).symm⟩,
    ⟨fun a => h.insertions.isImage _, fun a => h.insertions.source_eq _,
      fun a => h.insertions.point_eq _, fun a => h.insertions.velocity_eq _,
      fun a => h.insertions.base_eq _, fun a => h.insertions.point_of_notMem _,
      fun a => h.insertions.velocity_of_notMem _⟩, fun a => h.form_eq _, fun a => h.limit_eq _,
    fun a => h.point_eq _, fun a => h.gauge_eq _⟩, fun a => hi _⟩

/-- Different ends of a net have different labels. -/
theorem SolvedHalf.IsNet.nodup_labels [Nonempty N] {L : SolvedHalf ϑ F A c}
    {m : Multiset (LabelledHalf ϑ N Λ J)} {i : Λ → N → K} (h : L.IsNet m i)
    (hm : ∀ p ∈ m, Injective fun q : p.ends × N => p.copy q.1 q.2) :
    (LabelledHalf.labels m).Nodup := by
  obtain ⟨α, _, p, φ, j, g, rfl, h, hi⟩ := h
  rw [LabelledHalf.labels_univ, Fintype.nodup_map_univ_iff_injective]
  rintro ⟨a, x⟩ ⟨a', x'⟩ hxx
  let y : N := Classical.arbitrary N
  have h1 : φ a ((p a).copy x y) = φ a' ((p a').copy x' y) :=
    (hi a x y).trans ((congrArg (fun l => i l y) hxx).trans (hi a' x' y).symm)
  obtain ⟨rfl, h2⟩ :=
    Sigma.mk.inj_iff.1 (h.isSum.bijective_slices.1 (a₁ := ⟨a, _⟩) (a₂ := ⟨a', _⟩) h1)
  have h3 := hm _ (Multiset.mem_map_of_mem _ (Finset.mem_univ a)) (a₁ := (x, y)) (a₂ := (x', y))
    (eq_of_heq h2)
  rw [show x = x' from congrArg Prod.fst h3]

/-- The parts for all labels are the slices of a net. -/
theorem SolvedHalf.IsNet.exists_mem_labels {L : SolvedHalf ϑ F A c}
    {m : Multiset (LabelledHalf ϑ N Λ J)} {i : Λ → N → K} (h : L.IsNet m i)
    (hm : ∀ p ∈ m, Surjective fun q : p.ends × N => p.copy q.1 q.2) (y : K) :
    ∃ l ∈ LabelledHalf.labels m, ∃ z, i l z = y := by
  obtain ⟨α, _, p, φ, j, g, rfl, h, hi⟩ := h
  obtain ⟨⟨a, y⟩, rfl⟩ := h.isSum.bijective_slices.2 y
  have h1 := Multiset.mem_map_of_mem p (Finset.mem_univ a)
  obtain ⟨⟨x, z⟩, rfl⟩ := hm _ h1 y
  exact ⟨_, LabelledHalf.mem_labels.2 ⟨_, h1, x, rfl⟩, z, (hi a x z).symm⟩

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ K] [MeasurableSpace K] [BorelSpace K] {hF : IsLocalFrameOn J E' ∞ F univ}
  {S : SliceTerm hF pairTwist} {W : Set K}

section

variable {γ : Type} [Fintype γ] {K' : γ → Type} [∀ r, TopologicalSpace (K' r)]
  [∀ r, ChartedSpace H' (K' r)] [∀ r, MulAction (Fin 2 → ℤˣ) (K' r)]
  {f : ∀ r, Fin 3 → (y : K' r) → TangentSpace J y} {A' : ∀ r, K' r → Matrix (Fin 4) (Fin 4) ℝ}
  {c' : ∀ r, K' r → ℍ[ℝ]} {L : SolvedHalf ϑ F A c}
  {R : SolvedHalf ϑ (fun k y => -F k y) (fun y => -A y) c}
  {M : ∀ r, SolvedHalf ϑ (f r) (A' r) (c' r)}
  {Q : ∀ r, SolvedHalf ϑ (fun k y => -f r k y) (fun y => -A' r y) (c' r)}
  {m n : γ → Multiset (LabelledHalf ϑ N Λ' J)} {z : γ → Λ' → Λ} {i : Λ → N → K}
  {i' : ∀ r, Λ' → N → K' r} [∀ r, IsManifold J ∞ (K' r)] [∀ r, MeasurableSpace (K' r)]
  [∀ r, BorelSpace (K' r)] {hF' : IsLocalFrameOn J E' ∞ (fun k y => -F k y) univ}
  {hf : ∀ r, IsLocalFrameOn J E' ∞ (f r) univ}
  {hf' : ∀ r, IsLocalFrameOn J E' ∞ (fun k y => -f r k y) univ} {S' : SliceTerm hF' pairTwist}
  {P : ∀ r, SliceTerm (hf r) pairTwist} {P' : ∀ r, SliceTerm (hf' r) pairTwist} {W' : Set K}
  {X X' : ∀ r, Set (K' r)}

/-- **The sign of the union of two nets**, which are divided into groups: it is the product of the
signs of the groups. -/
theorem SolvedHalf.IsNet.hasSign [Nonempty K] (hL : L.IsNet (∑ r, (m r).map (.map (z r))) i)
    (hR : R.IsNet (∑ r, (n r).map (.map (z r))) i) (hM : ∀ r, (M r).IsNet (m r) (i' r))
    (hQ : ∀ r, (Q r).IsNet (n r) (i' r))
    (hn : ∀ r, ∀ q ∈ n r, Surjective fun p : q.ends × N => q.copy p.1 p.2)
    (hl : ∀ r, LabelledHalf.labels (n r) ⊆ LabelledHalf.labels (m r))
    (hL' : L.IsRegular S W) (hR' : R.IsRegular S' W') (hM' : ∀ r, (M r).IsRegular (P r) (X r))
    (hQ' : ∀ r, (Q r).IsRegular (P' r) (X' r)) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (h : ∀ r, (M r).Glues (Q r)) {s : γ → ℤ} (hs : ∀ r, HasSign U (M r) (Q r) (s r)) :
    L.Glues R ∧ HasSign U L R (∏ r, s r) := by
  choose α h1 p φ j g hp hM hφ using hM
  choose β h2 q χ k g' hq hQ hχ using hQ
  obtain rfl : m = fun r => Finset.univ.val.map (p r) := funext fun r => (hp r).symm
  obtain rfl : n = fun r => Finset.univ.val.map (q r) := funext fun r => (hq r).symm
  simp only [Multiset.map_map, sum_map_eq] at hL hR
  obtain ⟨φ', j', l, hL, hLi⟩ := hL.exists_isSum
  obtain ⟨χ', k', l', hR, hRi⟩ := hR.exists_isSum
  have h3 : ∀ r, ∃ ψ : K' r → K, IsFrameEmbedding J J (Fin 2 → ℤˣ) (f r) F ψ ∧
      ∀ a y, ψ (φ r a y) = φ' ⟨r, a⟩ y := fun r => by
    refine exists_isFrameEmbedding_of_sigma (hM r).isSum.isFrameEmbedding
      (hM r).isSum.bijective_slices (fun a => hL.isSum.isFrameEmbedding ⟨r, a⟩) ?_
    rintro ⟨a, y⟩ ⟨a', y'⟩ h4
    have h5 := hL.isSum.bijective_slices.1 (a₁ := ⟨⟨r, a⟩, y⟩) (a₂ := ⟨⟨r, a'⟩, y'⟩) h4
    cases h5
    rfl
  choose ψ hψ hψφ using h3
  have h4 : ∀ r b y, ψ r (χ r b y) = χ' ⟨r, b⟩ y := fun r b y => by
    have h5 : q r b ∈ Finset.univ.val.map (q r) := Multiset.mem_map_of_mem _ (Finset.mem_univ b)
    obtain ⟨⟨x, t⟩, rfl⟩ := hn r _ h5 y
    obtain ⟨p', hp', x', hx'⟩ := LabelledHalf.mem_labels.1
      (hl r (LabelledHalf.mem_labels.2 ⟨_, h5, x, rfl⟩))
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp'
    refine (congrArg (ψ r) ((hχ r b x t).trans (hx' ▸ (hφ r a x' t).symm))).trans ?_
    refine (hψφ r a _).trans ((hLi ⟨r, a⟩ x' t).trans (Eq.trans ?_ (hRi ⟨r, b⟩ x t).symm))
    exact congrArg (fun l => i (z r l) t) hx'
  obtain ⟨j₁, g₁, hL₁⟩ := hL.exists_group (θ := fun r a => ⟨r, a⟩) bijective_id hM hψ hψφ
  obtain ⟨k₁, l₁, hR₁⟩ := hR.exists_group (θ := fun r a => ⟨r, a⟩) bijective_id hQ
    (fun r => (hψ r).neg) h4
  refine hL₁.hasSign hU hR₁ hL' hR' hM' hQ' ((eventually_ge_atTop 1).mono fun T hT =>
    L.toTwistedHalf.exists_isUnion R.toTwistedHalf hT) h hs fun r => ?_
  obtain ⟨t, t', ht, ht', h5⟩ := exists_hasSign (L := fun _ : Unit => M r)
    (R := fun _ : Unit => Q r) hU (fun _ => hM' r) (fun _ => hQ' r) fun _ _ => h r
  rw [(hs r).eq hU (h r) (h5 () ())]
  rcases ht () with h6 | h6 <;> rcases ht' () with h7 | h7 <;> simp [h6, h7]

end

variable [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The three-manifold `N` with its data is a part of `K`. -/
structure IsEnd {e : Fin 3 → (y : N) → TangentSpace J y} {he : IsLocalFrameOn J E' ∞ e univ}
    (B : N → Matrix (Fin 4) (Fin 4) ℝ) (b : N → ℍ[ℝ]) (T : SliceTerm he pairTwist) (V : Set N)
    {hF : IsLocalFrameOn J E' ∞ F univ} (A : K → Matrix (Fin 4) (Fin 4) ℝ) (c : K → ℍ[ℝ])
    (S : SliceTerm hF pairTwist) (W : Set K) (i : N → K) : Prop where
  isFrameEmbedding : IsFrameEmbedding J J (Fin 2 → ℤˣ) e F i
  turn_eq (y : N) : A (i y) = B y
  field_eq (y : N) : c (i y) = b y
  toFun_eq (D : Fin 3 → K → ℍ[ℝ]) (k : Fin 3) (y : N) :
    S.toFun D k (i y) = T.toFun (fun k y => D k (i y)) k y
  deriv_eq (D d : Fin 3 → K → ℍ[ℝ]) (k : Fin 3) (y : N) :
    S.deriv D d k (i y) = T.deriv (fun k y => D k (i y)) (fun k y => d k (i y)) k y
  mem_iff (y : N) : i y ∈ W ↔ y ∈ V

variable {e : Λ → Fin 3 → (y : N) → TangentSpace J y}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (e l) univ}

/-- The solution is regular, and the data at the ends are given by the labels. -/
structure LabelledHalf.IsAt (p : LabelledHalf ϑ N Λ J) (B : Λ → N → Matrix (Fin 4) (Fin 4) ℝ)
    (b : Λ → N → ℍ[ℝ]) (T : ∀ l, SliceTerm (he l) pairTwist) (V : Set N) : Prop where
  bijective : Bijective fun q : p.ends × N => p.copy q.1 q.2
  exists_isRegular : ∃ (_ : IsManifold J ∞ p.slices) (_ : MeasurableSpace p.slices)
    (_ : BorelSpace p.slices) (hp : IsLocalFrameOn J E' ∞ p.frame univ)
    (S : SliceTerm hp pairTwist) (W : Set p.slices), p.half.IsRegular S W ∧ ∀ x,
      IsEnd (B (p.label x)) (b (p.label x)) (T (p.label x)) V p.turn p.field S W (p.copy x)

variable {B : Λ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Λ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : Set N}

/-- **Nets exist.** -/
theorem SolvedHalf.exists_isNet [Nonempty K] {m : Multiset (LabelledHalf ϑ N Λ J)}
    (hm : ∀ p ∈ m, p.IsAt B b T V) {i : Λ → N → K}
    (hi : ∀ l ∈ LabelledHalf.labels m, IsEnd (B l) (b l) (T l) V A c S W (i l))
    (hl : (LabelledHalf.labels m).Nodup)
    (hb : BijOn (fun q : Λ × N => i q.1 q.2) {q | q.1 ∈ LabelledHalf.labels m} univ) :
    ∃ L : SolvedHalf ϑ F A c, L.IsNet m i ∧ L.IsRegular S W := by
  obtain ⟨α, _, p, rfl⟩ : ∃ (α : Type) (_ : Fintype α) (p : α → LabelledHalf ϑ N Λ J),
      Finset.univ.val.map p = m := ⟨Fin m.toList.length, _, m.toList.get, by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have hp : ∀ a, (p a).IsAt B b T V := fun a =>
    hm _ (Multiset.mem_map_of_mem _ (Finset.mem_univ a))
  have h0 : ∀ a x, (p a).label x ∈ LabelledHalf.labels (Finset.univ.val.map p) := fun a x =>
    LabelledHalf.mem_labels.2 ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ a), x, rfl⟩
  replace hi := fun a x => hi _ (h0 a x)
  have h00 : ∀ {a x y a' x' y'}, i ((p a).label x) y = i ((p a').label x') y' →
      (⟨a, x⟩ : Σ a, (p a).ends) = ⟨a', x'⟩ ∧ y = y' := fun {a x y a' x' y'} h => by
    have h1 : ((p a).label x, y) = ((p a').label x', y') := hb.injOn (h0 a x) (h0 a' x') h
    rw [LabelledHalf.labels_univ, Fintype.nodup_map_univ_iff_injective] at hl
    exact ⟨hl (congrArg Prod.fst h1), congrArg Prod.snd h1⟩
  have h01 : ∀ z, ∃ a x y, i ((p a).label x) y = z := fun z => by
    obtain ⟨⟨l, y⟩, hl, rfl⟩ := hb.surjOn (mem_univ z)
    obtain ⟨_, hp, x, rfl⟩ := LabelledHalf.mem_labels.1 hl
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨a, x, y, rfl⟩
  choose h1 h2 h3 hf P Q hP hPi using fun a => (hp a).exists_isRegular
  have : Nonempty N := (h01 (Classical.arbitrary K)).elim fun a ⟨x, y, _⟩ => ⟨y⟩
  have : Nonempty α := (h01 (Classical.arbitrary K)).nonempty
  have hc : ∀ a y, ∃ x z, (p a).copy x z = y := fun a y => by
    obtain ⟨q, hq⟩ := (hp a).bijective.2 y
    exact ⟨q.1, q.2, hq⟩
  have h4 : ∀ a, ∃ φ : (p a).slices → K, IsFrameEmbedding J J (Fin 2 → ℤˣ) (p a).frame F φ ∧
      ∀ x y, φ ((p a).copy x y) = i ((p a).label x) y := fun a => by
    refine exists_isFrameEmbedding_of_sigma (K := fun _ => N) (fun x => (hPi a x).isFrameEmbedding)
      ((hp a).bijective.comp (Equiv.sigmaEquivProd _ _).bijective)
      (fun x => (hi a x).isFrameEmbedding) ?_
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨h5, rfl⟩ := h00 h
    cases h5
    rfl
  choose φ hφ hφi using h4
  have h5 : Bijective fun q : Σ a, (p a).slices => φ q.1 q.2 := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨a, y⟩ ⟨a', y'⟩ h
      obtain ⟨x, z, rfl⟩ := hc a y
      obtain ⟨x', z', rfl⟩ := hc a' y'
      dsimp only at h
      rw [hφi, hφi] at h
      obtain ⟨h6, rfl⟩ := h00 h
      cases h6
      rfl
    · obtain ⟨a, x, y, rfl⟩ := h01 z
      exact ⟨⟨a, (p a).copy x y⟩, hφi a x y⟩
  have h6 : ∀ a y, A (φ a y) = (p a).turn y := fun a y => by
    obtain ⟨x, z, rfl⟩ := hc a y
    rw [hφi, (hi a x).turn_eq, (hPi a x).turn_eq]
  have h7 : ∀ a y, c (φ a y) = (p a).field y := fun a y => by
    obtain ⟨x, z, rfl⟩ := hc a y
    rw [hφi, (hi a x).field_eq, (hPi a x).field_eq]
  have h8 : ∀ a D k y, S.toFun D k (φ a y) = (P a).toFun (fun k y => D k (φ a y)) k y :=
    fun a D k y => by
      obtain ⟨x, z, rfl⟩ := hc a y
      rw [hφi, (hi a x).toFun_eq, (hPi a x).toFun_eq]
      simp only [hφi]
  have h9 : ∀ a D d k y, S.deriv D d k (φ a y) =
      (P a).deriv (fun k y => D k (φ a y)) (fun k y => d k (φ a y)) k y := fun a D d k y => by
    obtain ⟨x, z, rfl⟩ := hc a y
    rw [hφi, (hi a x).deriv_eq, (hPi a x).deriv_eq]
    simp only [hφi]
  obtain ⟨L, j, g, hL, hL'⟩ := SolvedHalf.exists_isSum hφ h5 h6 h7 h8 h9 hP
  refine ⟨L, ⟨α, _, p, φ, j, g, rfl, hL, hφi⟩, ?_⟩
  convert hL'
  ext z
  obtain ⟨a, x, y, rfl⟩ := h01 z
  rw [(hi a x).mem_iff, ← hφi, mem_iUnion_image_iff h5.1, (hPi a x).mem_iff]

end FurtherProofs.PropertyP
