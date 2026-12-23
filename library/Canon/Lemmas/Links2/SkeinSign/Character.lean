/-
Invariants of framed links that do not change when a crossing is smoothed.
-/
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Lemmas.Skein.LinkingSign.Engine

/-!
# Signs of framed links that smoothings keep

A sign of the framed links of a connected oriented 3-manifold that isotopies, smoothings of
crossings and further trivial framed knots leave unchanged, and that is multiplicative for disjoint
unions, is the value of a character of the fundamental group on the core curves.

## Main statements

* `Published2.SkeinSign.apply_eq_prod`: a multiplicative function is the product of its values on
  the components.
* `Published2.SkeinSign.exists_eq_modTwoClass`: functions that are not multiplicative.
* `Published2.SkeinSign.exists_eq_characterValue`: the character.
-/

open scoped Manifold ContDiff
open Skein FundamentalGroup

namespace Published2.SkeinSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {r : FramedLink I M → ℤˣ}

/-- The framed knot given by one band of a family. -/
def knotOf {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n) :
    FramedLink I M where
  carrier := bandSet fun _ : Fin 1 => b i
  exists_bands := ⟨1, _, hb.reindex (Function.injective_of_subsingleton fun _ : Fin 1 => i), rfl⟩

/-- A multiplicative function of framed links is the product of its values on the components. -/
theorem apply_eq_prod (hr : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → r L'' = r L * r L') {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) : r L = ∏ i, r (knotOf hb i) := by
  induction n generalizing L with
  | zero =>
    have h : L = ∅ := FramedLink.ext (by
      rw [hL, FramedLink.coe_empty, Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨i, -⟩
      exact i.elim0)
    rw [h, Fin.prod_univ_zero]
    exact left_eq_mul.1 (hr ∅ ∅ ∅ (by simp) (by simp))
  | succ n ih =>
    have hb' := hb.reindex (Fin.succ_injective n)
    let L' : FramedLink I M := ⟨bandSet fun i : Fin n => b i.succ, n, _, hb', rfl⟩
    rw [Fin.prod_univ_succ, hr (knotOf hb 0) L' L ?_ ?_, ih hb' (L := L') rfl]
    · rfl
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, s, t, ht, rfl⟩ ⟨j, s', t', ht', h⟩
      exact Fin.succ_ne_zero j (hb.2.2.2.1 _ _ _ _ _ _ ht' ht h).1
    · rw [hL]
      ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        induction i using Fin.cases with
        | zero => exact Or.inl ⟨0, s, t, ht, rfl⟩
        | succ j => exact Or.inr ⟨j, s, t, ht, rfl⟩
      · rintro (⟨-, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
        exacts [⟨0, s, t, ht, rfl⟩, ⟨j.succ, s, t, ht, rfl⟩]

/-- **Functions that smoothings keep.** In a connected oriented 3-manifold, a function of framed
links that isotopies, smoothings and further trivial framed knots leave unchanged is a function of
the class in the first homology with coefficients `ℤ/2`. -/
theorem exists_eq_modTwoClass [ConnectedSpace M] {V : Type*} {f : FramedLink I M → V}
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (h₁ : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (h₂ : ∀ L L₀ L₁ : FramedLink I M, IsSkeinTriple o L L₀ L₁ → f L₀ = f L ∧ f L₁ = f L)
    (h₃ : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → f L' = f L) :
    ∃ g : ModTwoClass M x → V, ∀ L, f L = g (L.modTwoClass x) := by
  have key : Function.FactorsThrough f (FramedLink.modTwoClass x) := fun K K' h => by
    obtain ⟨n, c, γ, hc, hγ⟩ := K.exists_hasCores_forall_representsLoop x
    obtain ⟨n', c', γ', hc', hγ'⟩ := K'.exists_hasCores_forall_representsLoop x
    refine ((FramedLink.iff_of_forall_monoidHom_units o hE x (fun L => f L = f K)
      (fun L L' hL => by rw [h₁ L L' hL]) (fun L L₀ L₁ hL => by
        rw [(h₂ L L₀ L₁ hL).1, (h₂ L L₀ L₁ hL).2]; exact ⟨.rfl, .rfl⟩)
      (fun L L' hL => by rw [h₃ L L' hL]) (hc.hasCoreClasses hγ) (hc'.hasCoreClasses hγ')
      fun α => ?_).1 rfl).symm
    have h1 := FramedLink.modTwoClass_eq_iff.1 h α
    rw [hc.characterValue_eq hγ, hc'.characterValue_eq hγ'] at h1
    rw [Multiset.map_map, Multiset.map_map]
    exact h1
  have : Nonempty V := ⟨f ∅⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff f).1 key
  exact ⟨g, congrFun hg⟩

/-- **Signs that smoothings keep are characters.** In a connected oriented 3-manifold, a sign of
framed links that isotopies, smoothings and further trivial framed knots leave unchanged and that
is multiplicative for disjoint unions is the value of a homomorphism `χ : π₁(M, x) → {1, -1}` on
the core curves. -/
theorem exists_eq_characterValue [ConnectedSpace M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (x : M)
    (h₁ : ∀ L L' : FramedLink I M, L.IsotopicB L' → r L = r L')
    (h₂ : ∀ L L₀ L₁ : FramedLink I M, IsSkeinTriple o L L₀ L₁ → r L₀ = r L ∧ r L₁ = r L)
    (h₃ : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → r L' = r L)
    (h₄ : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → r L'' = r L * r L') :
    ∃ χ : FundamentalGroup M x →* ℤˣ, ∀ L, r L = L.characterValue x χ := by
  have key {L L' : FramedLink I M} {s s' : Multiset (FundamentalGroup M x)}
      (hs : L.HasCoreClasses x s) (hs' : L'.HasCoreClasses x s')
      (h : ∀ α : FundamentalGroup M x →* ℤˣ, (s.map α).prod = (s'.map α).prod) : r L = r L' := by
    have h1 : r L = 1 ↔ r L' = 1 := FramedLink.iff_of_forall_monoidHom_units o hE x
      (fun K => r K = 1) (fun K K' hK => by rw [h₁ K K' hK])
      (fun K K₀ K₁ hK => by rw [(h₂ K K₀ K₁ hK).1, (h₂ K K₀ K₁ hK).2]; exact ⟨.rfl, .rfl⟩)
      (fun K K' hK => by rw [h₃ K K' hK]) hs hs' h
    rcases Int.units_eq_one_or (r L) with e | e <;>
      rcases Int.units_eq_one_or (r L') with e' | e' <;> simp [e, e'] at h1 ⊢
  choose K c hc hγ using fun g => Homotopy.exists_hasCores_representsLoop (I := I) hE x
    (fun _ : Fin 1 => g)
  -- the value on a link with given core classes
  have hprod (L : FramedLink I M) (n : ℕ) (c' : Fin n → C(Circle, M))
      (γ : Fin n → FundamentalGroup M x) (hc' : L.HasCores c')
      (hγ' : ∀ i, RepresentsLoop (γ i) (c' i)) : r L = ∏ i, r (K (γ i)) := by
    obtain ⟨b, hb, hL, hbc⟩ := hc'
    rw [apply_eq_prod h₄ hb hL]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (knotOf hb i).HasCores fun _ : Fin 1 => c' i := ⟨_, hb.reindex
      (Function.injective_of_subsingleton fun _ : Fin 1 => i), rfl, fun _ s => hbc i s⟩
    exact key (hi.hasCoreClasses fun _ => hγ' i) ((hc (γ i)).hasCoreClasses (hγ (γ i)))
      fun α => rfl
  refine ⟨MonoidHom.mk' (fun g => r (K g)) fun g h => ?_, fun L => ?_⟩
  · obtain ⟨L, c', hc', hγ'⟩ := Homotopy.exists_hasCores_representsLoop (I := I) hE x ![g, h]
    have h1 := hprod L 2 c' _ hc' hγ'
    rw [Fin.prod_univ_two] at h1
    rw [key ((hc (g * h)).hasCoreClasses (hγ (g * h))) (hc'.hasCoreClasses hγ') fun α => by
      simp only [Fin.univ_val_map, List.ofFn_succ, Matrix.cons_val_zero, Multiset.map_coe,
        Multiset.prod_coe, List.map_cons, List.prod_cons, Matrix.cons_val_succ, List.ofFn_zero,
        List.map_nil, List.prod_nil, mul_one, map_mul]]
    exact h1
  · obtain ⟨n, c', γ, hc', hγ'⟩ := L.exists_hasCores_forall_representsLoop x
    rw [hc'.characterValue_eq hγ', hprod L n c' γ hc' hγ']
    rfl

end Published2.SkeinSign
