import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Split
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Links
import Canon.Lemmas.FurtherTheory.TrivialRT.LineStates
import Mathlib.Combinatorics.Colex

/-!
# The insertions of a surface at one triangle

## Main results

* `FurtherTheory.EulerRT.sum_surfaceFactorWith_first`: only the sum of the exponents on each
  surface matters.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

section Joined

variable {K : StratifiedComplex (trivialRTLabel k) 0} {s : Finset ℕ} {t t' t'' : SurfaceCell K}

theorem surfaceJoined_mono {s' : Finset ℕ} (hs : s' ⊆ s) (h : SurfaceJoined K s t t') :
    SurfaceJoined K s' t t' := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨f, σ, hs', h'⟩ := hbc
    exact ih.tail ⟨f, σ, hs.trans hs', h'⟩

/-- The first triangle of its surface. -/
def IsFirst (t : SurfaceCell K) : Prop :=
  ∀ t', SurfaceJoined K ∅ t t' → toColex t.cell ≤ toColex t'.cell

theorem exists_isFirst (t : SurfaceCell K) : ∃ t', SurfaceJoined K ∅ t t' ∧ IsFirst t' := by
  obtain ⟨t', ht', hmin⟩ := Set.exists_min_image {t' | SurfaceJoined K ∅ t t'}
    (fun t' => toColex t'.cell) (Set.toFinite _) ⟨t, .refl⟩
  exact ⟨t', ht', fun s hs => hmin s (ht'.trans hs)⟩

theorem IsFirst.eq (h : IsFirst t) (h' : IsFirst t') (hj : SurfaceJoined K ∅ t t') : t = t' :=
  SurfaceCell.ext_cell (toColex_inj.1 ((h t' hj).antisymm (h' t (SurfaceJoined.symm hj))))

/-- The first triangle of the surface of a triangle. -/
def first (t : SurfaceCell K) : SurfaceCell K := (exists_isFirst t).choose

theorem joined_first (t : SurfaceCell K) : SurfaceJoined K ∅ t (first t) :=
  (exists_isFirst t).choose_spec.1

theorem isFirst_first (t : SurfaceCell K) : IsFirst (first t) :=
  (exists_isFirst t).choose_spec.2

theorem first_eq_iff : first t' = t ↔ IsFirst t ∧ SurfaceJoined K ∅ t t' := by
  refine ⟨?_, fun ⟨h, hj⟩ => ((h.eq (isFirst_first t') (hj.trans (joined_first t')))).symm⟩
  rintro rfl
  exact ⟨isFirst_first t', SurfaceJoined.symm (joined_first t')⟩

end Joined

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (cin : ObjectColouring M.complex) (cout : ObjectColouring N.complex)
  {F : (∀ f : Flag W.complex, Fin f.1.label.rank) → k}
  (hF : ∀ a a', (∀ (f : Flag W.complex) (e : LineCell W.complex), f.2.1 = e.cell → a f = a' f) →
    F a = F a')

open Classical in
include hW hF in
/-- A power of the insertion may be moved to another triangle of the surface. -/
theorem sum_surfaceFactorWith_update [Fintype (∀ f : Flag W.complex, Fin f.1.label.rank)]
    {t t' : SurfaceCell W.complex} (h : SurfaceJoined W.complex ∅ t t')
    (n : SurfaceCell W.complex → ℤ) (m : ℤ) :
    ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap
        (Function.update n t (n t + m)) cin cout a =
      ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap
        (Function.update n t' (n t' + m)) cin cout a := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨f, σ, -, hb, hc, hcard, hσ⟩ := hbc
    obtain ⟨v, hv⟩ : f.Nonempty := card_pos.1 (by omega)
    exact ih.trans (sum_surfaceFactorWith_joined hW.hasFacets
      (.single ⟨f, σ, singleton_subset_iff.2 hv, hb, hc, hcard, hσ⟩) F hF n m cin cout)

open Classical in
include hW hF in
/-- The insertions may be gathered at the first triangles of the surfaces. -/
theorem sum_surfaceFactorWith_first [Fintype (∀ f : Flag W.complex, Fin f.1.label.rank)]
    [Fintype (SurfaceCell W.complex)] (n : SurfaceCell W.complex → ℤ) :
    ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap n cin cout a =
      ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap
        (fun t => ∑ t' with first t' = t, n t') cin cout a := by
  suffices key : ∀ S : Finset (SurfaceCell W.complex),
      ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap n cin cout a =
      ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap
        (fun t => (if t ∈ S then 0 else n t) + ∑ t' ∈ S with first t' = t, n t') cin cout a by
    simpa using key univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | @insert t₀ S ht₀ ih =>
    rw [ih]
    let N₀ : SurfaceCell W.complex → ℤ := fun t =>
      (if t ∈ insert t₀ S then 0 else n t) + ∑ t' ∈ S with first t' = t, n t'
    have h : (fun t => (if t ∈ S then 0 else n t) + ∑ t' ∈ S with first t' = t, n t') =
        Function.update N₀ t₀ (N₀ t₀ + n t₀) := funext fun t => by
      by_cases ht : t = t₀
      · subst ht
        simp only [N₀, Function.update_self, if_neg ht₀, if_pos (mem_insert_self t S)]
        ring
      · simp [N₀, ht]
    have h' : (fun t => (if t ∈ insert t₀ S then 0 else n t) +
        ∑ t' ∈ insert t₀ S with first t' = t, n t') =
        Function.update N₀ (first t₀) (N₀ (first t₀) + n t₀) := funext fun t => by
      rw [filter_insert]
      by_cases ht : t = first t₀
      · subst ht
        rw [if_pos rfl, Function.update_self, sum_insert (by simp [ht₀])]
        simp only [N₀]
        ring
      · rw [if_neg (Ne.symm ht), Function.update_of_ne ht]
    rw [h, h']
    exact sum_surfaceFactorWith_update hW cin cout hF (joined_first t₀) N₀ (n t₀)

variable (W) in
/-- The simplices of the surface of a triangle. -/
abbrev SurfaceFace (t : SurfaceCell W.complex) : Type :=
  {s : Finset ℕ // (∃ σ, W.complex.label s = some ⟨2, σ⟩) ∧
    ∃ t' : SurfaceCell W.complex, SurfaceJoined W.complex ∅ t t' ∧ s ⊆ t'.cell}

variable (c : GraphChoices W.complex)
  (hc : ∀ z, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2)

/-- The simplices of the surface of a first triangle are its triangles, edges and vertices. -/
def surfaceFace {t : SurfaceCell W.complex} :
    {t' : SurfaceCell W.complex // first t' = t} ⊕ {l : Link W // first l.triangle = t} ⊕
      {z : SurfaceVertex W.complex // first (c.anchor z) = t} → SurfaceFace W t
  | .inl t' => ⟨t'.1.cell, ⟨_, t'.1.label_eq⟩, t'.1, (first_eq_iff.1 t'.2).2, subset_rfl⟩
  | .inr (.inl l) => ⟨l.1.edge, (l.1.spec hW).2.2, l.1.triangle, (first_eq_iff.1 l.2).2,
      (l.1.spec hW).1⟩
  | .inr (.inr z) => ⟨{z.1.1.1}, ⟨_, z.1.2⟩, c.anchor z.1, (first_eq_iff.1 z.2).2,
      singleton_subset_iff.2 (hc z.1).1⟩

theorem surfaceFace_bijective {t : SurfaceCell W.complex} (ht : IsFirst t) :
    Function.Bijective (surfaceFace hW c hc (t := t)) := by
  refine ⟨fun x y h => ?_, fun ⟨s, ⟨σ, hσ⟩, t', ht', hs⟩ => ?_⟩
  · have h' : (surfaceFace hW c hc x).1 = (surfaceFace hW c hc y).1 := congrArg Subtype.val h
    have hcard := congrArg card h'
    rcases x with x | x | x <;> rcases y with y | y | y <;>
      simp only [surfaceFace, show ∀ t : SurfaceCell W.complex, t.cell.card = 3 from fun t =>
        t.card_eq, (Link.spec hW _).2.1, card_singleton] at hcard <;>
      first
        | omega
        | skip
    · exact congrArg _ (Subtype.ext (SurfaceCell.ext_cell h'))
    · exact congrArg _ (congrArg _ (Subtype.ext (Link.edge_injective hW h')))
    · obtain ⟨⟨⟨v, σ⟩, hσ⟩, hz⟩ := x
      obtain ⟨⟨⟨v', σ'⟩, hσ'⟩, hz'⟩ := y
      obtain rfl : v = v' := singleton_injective h'
      cases hσ.symm.trans hσ'
      rfl
  · have hle := W.complex.card_le hσ
    have hpos :=
      (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl) : s ∈ W.complex.faces)).card_pos
    simp only [Fin.isValue, Fin.val_two, add_zero] at hle
    obtain h3 | h2 | h1 : s.card = 3 ∨ s.card = 2 ∨ s.card = 1 := by omega
    · exact ⟨.inl ⟨t', first_eq_iff.2 ⟨ht, ht'⟩⟩, Subtype.ext
        (eq_of_subset_of_card_le hs (by rw [h3]; exact t'.card_eq.le)).symm⟩
    · obtain ⟨l, rfl⟩ := Link.exists_edge_eq hW h2 hσ
      exact ⟨.inr (.inl ⟨l, first_eq_iff.2 ⟨ht, ht'.tail
        ⟨l.edge, σ, empty_subset _, hs, (l.spec hW).1, h2, hσ⟩⟩⟩), rfl⟩
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      have hl : t'.label = σ := by
        rcases hW.hasFacets.frontier t'.label_eq hs hσ with h | h
        · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
        · exact absurd h (lt_irrefl _)
      let z : SurfaceVertex W.complex := ⟨(v, σ), hσ⟩
      exact ⟨.inr (.inr ⟨z, first_eq_iff.2 ⟨ht, ht'.trans (surfaceJoined_mono (empty_subset _)
        (hW.surfaceJoined_of_mem hσ (singleton_subset_iff.1 hs) (hc z).1 hl (hc z).2))⟩⟩), rfl⟩

theorem finite_cells (K : StratifiedComplex (trivialRTLabel k) 0)
    (O : StratifiedComplex (trivialRTLabel k) 1) (f : ℕ → ℕ) :
    Finite (SurfaceCell K) ∧ Finite (Flag K) ∧ Finite (SameStrata.EdgePair K) ∧
      Finite {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell} :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

variable (W) in
theorem finite_link : Finite (Link W) :=
  have := (finite_cells W.complex M.complex W.inMap).2.2.1
  have := (finite_cells W.complex M.complex W.inMap).2.2.2
  have := (finite_cells W.complex N.complex W.outMap).2.2.2
  inferInstanceAs (Finite (_ ⊕ _ ⊕ _))

theorem finprod_link (g : Link W → k) : ∏ᶠ l, g l =
    (∏ᶠ q, g (.inl q)) * ((∏ᶠ q, g (.inr (.inl q))) * ∏ᶠ q, g (.inr (.inr q))) := by
  have := (finite_cells W.complex M.complex W.inMap).2.2.1
  have := (finite_cells W.complex M.complex W.inMap).2.2.2
  have := (finite_cells W.complex N.complex W.outMap).2.2.2
  have := Fintype.ofFinite (SameStrata.EdgePair W.complex)
  have := Fintype.ofFinite
    {q : SurfaceCell M.complex × SurfaceCell W.complex // q.1.cell.image W.inMap ⊆ q.2.cell}
  have := Fintype.ofFinite
    {q : SurfaceCell N.complex × SurfaceCell W.complex // q.1.cell.image W.outMap ⊆ q.2.cell}
  rw [finprod_eq_prod_of_fintype, Fintype.prod_sum_type, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (finprod_eq_prod_of_fintype _).symm
    (congrArg₂ (· * ·) (finprod_eq_prod_of_fintype _).symm (finprod_eq_prod_of_fintype _).symm)

/-- The factor of the state sum at the surfaces over triangles and edges. -/
theorem surfaceFactorWith_eq (n : SurfaceCell W.complex → ℤ)
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) :
    surfaceFactorWith M.complex N.complex W.inMap W.outMap n cin cout a =
      (∏ᶠ t, triangleWeightWith a t (n t)) * ∏ᶠ l : Link W, Link.entry cin cout
        (-simplexWeight M.complex N.complex W.inMap W.outMap l.edge) a l := by
  have hin : ∀ s : SurfaceCell M.complex,
      simplexWeight M.complex N.complex W.inMap W.outMap (s.cell.image W.inMap) = 1 := fun s =>
    if_pos (.inl ⟨_, s.mem_faces, rfl⟩)
  have hout : ∀ s : SurfaceCell N.complex,
      simplexWeight M.complex N.complex W.inMap W.outMap (s.cell.image W.outMap) = 1 := fun s =>
    if_pos (.inr ⟨_, s.mem_faces, rfl⟩)
  have h₁ : surfaceEndWeight a W.inMap True cin = ∏ᶠ q, Link.entry cin cout
      (-simplexWeight M.complex N.complex W.inMap W.outMap (Link.edge (W := W) (.inr (.inl q)))) a
        (.inr (.inl q)) := finprod_congr fun q => (if_pos trivial).trans
    (congrArg (fun m => Link.entry cin cout (-m) a (.inr (.inl q))) (hin q.1.1)).symm
  have h₂ : surfaceEndWeight a W.outMap False cout = ∏ᶠ q, Link.entry cin cout
      (-simplexWeight M.complex N.complex W.inMap W.outMap (Link.edge (W := W) (.inr (.inr q)))) a
        (.inr (.inr q)) := finprod_congr fun q => (if_neg not_false).trans
    (congrArg (fun m => Link.entry cin cout (-m) a (.inr (.inr q))) (hout q.1.1)).symm
  rw [finprod_link, ← h₁, ← h₂, ← mul_assoc, ← mul_assoc]
  rfl

/-- The symmetric Euler characteristic of the surface of a triangle. -/
def characteristic (t : SurfaceCell W.complex) : ℤ :=
  ∑ᶠ s : SurfaceFace W t, (-1) ^ (2 + 1 - s.1.card) *
    simplexWeight M.complex N.complex W.inMap W.outMap s.1

theorem finite_surfaceVertex (K : StratifiedComplex (trivialRTLabel k) 0) :
    Finite (SurfaceVertex K) :=
  haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  Finite.of_injective (fun z : SurfaceVertex K => (⟨{z.1.1}, by simp [z.2]⟩ :
    {s // (K.label s).isSome})) fun ⟨⟨v, x⟩, hz⟩ ⟨⟨v', x'⟩, hz'⟩ h => by
      obtain rfl : v = v' := singleton_injective (congrArg Subtype.val h)
      cases hz.symm.trans hz'
      rfl

open Classical in
include hW hc in
/-- The exponents of the state sum on a surface add up to its symmetric Euler characteristic. -/
theorem sum_triangleExponent [Fintype (SurfaceCell W.complex)] [Fintype (Link W)]
    {t : SurfaceCell W.complex} (ht : IsFirst t) :
    ∑ t' with first t' = t, c.triangleExponent M.complex N.complex W.inMap W.outMap t' =
      characteristic t + ∑ l : Link W with first l.triangle = t,
        simplexWeight M.complex N.complex W.inMap W.outMap l.edge := by
  have := finite_surfaceVertex (k := k) W.complex
  have := Fintype.ofFinite (SurfaceVertex W.complex)
  set w := simplexWeight M.complex N.complex W.inMap W.outMap with hw
  have htop : ∀ t : SurfaceCell W.complex, w t.cell = 2 := fun t => if_neg fun h => by
    have := hW.hasFacets.card_le t.cell h _ t.label_eq
    rw [show t.cell.card = 3 from t.card_eq] at this
    simp at this
  have hχ : characteristic t = ∑ t' with first t' = t, (2 : ℤ) -
      (∑ l : Link W with first l.triangle = t, w l.edge) +
        ∑ z : SurfaceVertex W.complex with first (c.anchor z) = t, w {z.1.1} := by
    rw [characteristic,
      ← finsum_comp_equiv (Equiv.ofBijective _ (surfaceFace_bijective hW c hc ht)),
      finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rw [sum_subtype (univ.filter fun t' => first t' = t) (p := fun t' => first t' = t) (by simp),
      sum_subtype (univ.filter fun l : Link W => first l.triangle = t)
        (p := fun l => first l.triangle = t) (by simp),
      sum_subtype (univ.filter fun z : SurfaceVertex W.complex => first (c.anchor z) = t)
        (p := fun z => first (c.anchor z) = t) (by simp), sub_eq_add_neg, add_assoc,
      ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t' _ => ?_)
      (congrArg₂ (· + ·) (sum_congr rfl fun l _ => ?_) (sum_congr rfl fun z _ => ?_))
    · change (-1) ^ (3 - t'.1.cell.card) * w t'.1.cell = 2
      rw [show t'.1.cell.card = 3 from t'.1.card_eq, htop]
      rfl
    · change (-1) ^ (3 - l.1.edge.card) * w l.1.edge = - w l.1.edge
      rw [(l.1.spec hW).2.1]
      ring
    · change (-1) ^ (3 - card {z.1.1.1}) * w {z.1.1.1} = w {z.1.1.1}
      rw [card_singleton]
      ring
  rw [hχ]
  simp only [triangleExponent, finsum_eq_sum_of_fintype, sum_add_distrib]
  have : ∑ t' with first t' = t, ∑ z, (if c.anchor z = t' then w {z.1.1} else 0) =
      ∑ z : SurfaceVertex W.complex with first (c.anchor z) = t, w {z.1.1} := by
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_ite_eq]
    simp
  rw [this]
  ring

open Classical in
include hW hc hF in
/-- The state sum with one insertion on each surface, to the power of its symmetric Euler
characteristic. -/
theorem sum_surfaceFactor_eq [i : Fintype (∀ f : Flag W.complex, Fin f.1.label.rank)]
    [Fintype (SurfaceCell W.complex)] [Fintype (Link W)] :
    ∑ a, F a * c.surfaceFactor W.inMap W.outMap cin cout a =
      ∑ a, F a * ((∏ t, triangleWeightWith a t (if IsFirst t then characteristic t else 0)) *
        ∏ l : Link W, Link.entry cin cout 0 a l) := by
  have := (finite_cells W.complex M.complex W.inMap).2.1
  have := Fintype.ofFinite (Flag W.complex)
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  set w := simplexWeight M.complex N.complex W.inMap W.outMap
  let n : SurfaceCell W.complex → ℤ := fun t => (if IsFirst t then characteristic t else 0) +
    ∑ l : Link W, if l.triangle = t then w l.edge else 0
  have hn : ∀ t,
      ∑ t' with first t' = t, c.triangleExponent M.complex N.complex W.inMap W.outMap t' =
        ∑ t' with first t' = t, n t' := fun t => by
    by_cases ht : IsFirst t
    · rw [sum_triangleExponent hW c hc ht]
      simp only [n, sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · have : first t = t := first_eq_iff.2 ⟨ht, .refl⟩
        rw [sum_eq_single_of_mem t (by simp [this]), if_pos ht]
        intro t' ht' hne
        refine if_neg fun h => hne ?_
        rw [← (mem_filter.1 ht').2]
        exact (first_eq_iff.2 ⟨h, .refl⟩).symm
      · rw [sum_comm, sum_filter]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_ite_eq]
        simp [w]
    · have : univ.filter (fun t' => first t' = t) = ∅ :=
        filter_eq_empty_iff.2 fun t' _ h => ht (first_eq_iff.1 h).1
      rw [this, sum_empty, sum_empty]
  have hline : ∀ (l : Link W) (a : ∀ f : Flag W.complex, Fin f.1.label.rank) y,
      F (Function.update a (l.strand hW) y) = F a := fun l a y => hF _ _ fun f e hf => by
    refine Function.update_of_ne (fun h => ?_) _ _
    obtain ⟨σ, hσ⟩ := (l.spec hW).2.2
    have h' := e.label_eq
    rw [← hf, h, show (l.strand hW).2.1 = l.edge from rfl, hσ] at h'
    exact absurd (Sigma.ext_iff.1 (Option.some.inj h')).1 (by simp)
  calc _ = ∑ a, F a * surfaceFactorWith M.complex N.complex W.inMap W.outMap n cin cout a := by
        refine Eq.trans (sum_surfaceFactorWith_first hW cin cout hF _) ?_
        rw [funext hn]
        exact (sum_surfaceFactorWith_first hW cin cout hF _).symm
    _ = ∑ a, F a * ((∏ t, triangleWeightWith a t (n t)) *
          ∏ l : Link W, Link.entry cin cout (-w l.edge) a l) := by
        refine sum_congr rfl fun a _ => congrArg _ ?_
        rw [surfaceFactorWith_eq, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    _ = _ := by
        refine (sum_mul_prod_eq (Link.strand hW) (fun l m a => Link.entry cin cout m a l)
          (fun l l' h m a y => Link.entry_update cin cout (f := l.strand hW)
            (fun h' => h (Link.edge_injective hW h')) m a y)
          (fun l m a φ => Link.sum_mul_entry hW cin cout l m a φ) F hline n _).trans ?_
        refine sum_congr rfl fun a _ => congrArg (F a * ·) (congrArg (· * _)
          (prod_congr rfl fun t _ => congrArg _ ?_))
        simp only [n]
        rw [add_assoc, ← sum_add_distrib]
        refine add_eq_left.2 (sum_eq_zero fun l _ => ?_)
        change (if l.triangle = t then w l.edge else 0) +
          (if l.triangle = t then -w l.edge else 0) = 0
        split_ifs <;> ring

open Classical in
include hW hc in
/-- The state sum with one insertion on each surface, over the states on the lines. -/
theorem stateSum_eq_finsum_links [IsEmpty (PointVertex W.complex)] :
    c.stateSum W.inMap W.outMap cin cout =
      c.regionWeight M.complex N.complex W.inMap W.outMap *
        ∑ᶠ a : ∀ f : Flag W.complex, Fin f.1.label.rank,
          (∑ᶠ x : {x // IsLineState W cin cout x},
              ∏ᶠ e : LineCell W.complex, c.edgeMatrix a e (x.1 e 1) (x.1 e 0)) *
            ((∏ᶠ t, triangleWeightWith a t (if IsFirst t then characteristic t else 0)) *
              ∏ᶠ l : Link W, Link.entry cin cout 0 a l) := by
  have hfin : ∀ K : StratifiedComplex (trivialRTLabel k) 0,
      Finite (∀ f : Flag K, Fin f.1.label.rank) ∧ Finite (∀ i : Incidence K, Fin i.1.label.rank) :=
    fun K => ⟨inferInstance, inferInstance⟩
  have := (hfin W.complex).1
  have := (hfin W.complex).2
  have := Fintype.ofFinite (∀ f : Flag W.complex, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence W.complex, Fin i.1.label.rank)
  have := (finite_cells W.complex M.complex W.inMap).1
  have := Fintype.ofFinite (SurfaceCell W.complex)
  have := finite_link W
  have := Fintype.ofFinite (Link W)
  refine (stateSum_eq_finsum hW c cin cout).trans (congrArg _ ?_)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (sum_congr rfl fun a _ => mul_comm _ _).trans
    ((sum_surfaceFactor_eq hW cin cout (fun a a' h => ?_) c hc).trans (sum_congr rfl fun a _ =>
      congrArg _ (congrArg₂ (· * ·) (finprod_eq_prod_of_fintype _).symm
        (finprod_eq_prod_of_fintype _).symm)))
  rw [← sum_edgeFactor_eq_finsum hW, ← sum_edgeFactor_eq_finsum hW]
  exact sum_congr rfl fun x _ => c.edgeFactor_congr cin cout h x

end FurtherTheory.EulerRT
