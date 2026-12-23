/-
The complex over the states of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.StateMaps

/-!
# The complex over the states of a diagram

Let the cohomology of the parts of a complex over the states of a diagram have labellings of the
circles as bases, and let operators change the labels.  If a map of complexes is injective on the
cohomology of the parts and respects the operators, and if the commutators of another one with them
are multiples of it, then the complex has Khovanov homology.

## Main definitions

* `SymplecticKhovanov.IsStateComplex o e deg n d d₀ z`: the labellings `z` are bases.
* `SymplecticKhovanov.IsCircleDot e deg d d₀ z a ε X X₀`: the operator `ε • X` changes the label of
  the circle through `a`.

## Main results

* `SymplecticKhovanov.IsStateComplex.nonempty_gradedCohomology_equiv`: Khovanov homology.
-/

open scoped DirectSum
open EmbeddedKahler KhovanovB Function FurtherProofs.SymplecticKhovanov SeidelSmith

noncomputable section

namespace SymplecticKhovanov

section Parts

variable {K S : Type*} [Field K] [PartialOrder S] {I I' I'' : S → Type*} {G G' G'' : Type*}
  {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'} {e'' : (Σ s, I'' s) ≃ G''} {deg : G → ℤ}
  {deg' : G' → ℤ} {deg'' : G'' → ℤ} {r r' : ℤ} {f g : (G →₀ K) →ₗ[K] (G' →₀ K)}
  {f₀ g₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)}

/-- The negative of a map with parts. -/
theorem IsTriangular.neg (h : IsTriangular e e' deg deg' r f f₀) :
    IsTriangular e e' deg deg' r (-f) fun s => -f₀ s where
  entries x y hxy := h.entries x y (neg_ne_zero.1 hxy)
  part_eq s x y := congrArg Neg.neg (h.part_eq s x y)

/-- A multiple of a map with parts. -/
theorem IsTriangular.smul (h : IsTriangular e e' deg deg' r f f₀) (c : K) :
    IsTriangular e e' deg deg' r (c • f) fun s => c • f₀ s where
  entries x y hxy := h.entries x y (right_ne_zero_of_mul hxy)
  part_eq s x y := congrArg (c • ·) (h.part_eq s x y)

/-- The sum of maps with parts. -/
theorem IsTriangular.add (hf : IsTriangular e e' deg deg' r f f₀)
    (hg : IsTriangular e e' deg deg' r g g₀) :
    IsTriangular e e' deg deg' r (f + g) fun s => f₀ s + g₀ s where
  entries x y hxy := by
    by_cases h : f (Finsupp.single (e x) 1) (e' y) = 0
    · exact hg.entries x y fun h' => hxy ((congrArg₂ (· + ·) h h').trans (add_zero 0))
    · exact hf.entries x y h
  part_eq s x y := congrArg₂ (· + ·) (hf.part_eq s x y) (hg.part_eq s x y)

/-- The difference of maps with parts. -/
theorem IsTriangular.sub (hf : IsTriangular e e' deg deg' r f f₀)
    (hg : IsTriangular e e' deg deg' r g g₀) :
    IsTriangular e e' deg deg' r (f - g) fun s => f₀ s - g₀ s where
  entries x y hxy := (hf.add hg.neg).entries x y fun h => hxy ((sub_eq_add_neg _ _).trans h)
  part_eq s x y := congrArg₂ (· - ·) (hf.part_eq s x y) (hg.part_eq s x y)

/-- The values of a linear map by those at the generators. -/
theorem apply_eq_sum {A B : Type*} (g : (A →₀ K) →ₗ[K] (B →₀ K)) (v : A →₀ K) (b : B) :
    g v b = v.sum fun a c => c * g (Finsupp.single a 1) b := by
  conv_lhs => rw [← v.sum_single]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (v a), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_one]

/-- The composite of maps with parts. -/
theorem IsTriangular.comp {g : (G' →₀ K) →ₗ[K] (G'' →₀ K)}
    {g₀ : ∀ s, (I' s →₀ K) →ₗ[K] (I'' s →₀ K)} (hg : IsTriangular e' e'' deg' deg'' r' g g₀)
    (hf : IsTriangular e e' deg deg' r f f₀) :
    IsTriangular e e'' deg deg'' (r + r') (g ∘ₗ f) fun s => g₀ s ∘ₗ f₀ s where
  entries x z h := by
    rw [LinearMap.comp_apply, apply_eq_sum] at h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, rfl⟩ := e'.surjective y
    have h1 := hf.entries x y (left_ne_zero_of_mul hy)
    have h2 := hg.entries y z (right_ne_zero_of_mul hy)
    exact ⟨h1.1.trans h2.1, by rw [h2.2, h1.2, add_assoc]⟩
  part_eq s x z := by
    have hi : Injective fun y => e' ⟨s, y⟩ := e'.injective.comp sigma_mk_injective
    have h1 : f₀ s (Finsupp.single x 1) =
        (f (Finsupp.single (e ⟨s, x⟩) 1)).comapDomain (fun y => e' ⟨s, y⟩) hi.injOn :=
      Finsupp.ext fun y => (hf.part_eq s x y).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_eq_sum, apply_eq_sum, h1]
    refine (Finset.sum_bij_ne_zero (fun y _ _ => e' ⟨s, y⟩) (fun y hy _ => by simpa using hy)
      (fun _ _ _ _ _ _ h => hi h) (fun y hy hne => ?_)
      fun y _ _ => congrArg (_ * ·) (hg.part_eq s y z).symm).symm
    obtain ⟨⟨t, y⟩, rfl⟩ := e'.surjective y
    obtain rfl : t = s := le_antisymm (hg.entries _ _ (right_ne_zero_of_mul hne)).1
      (hf.entries _ _ (left_ne_zero_of_mul hne)).1
    exact ⟨y, by simpa using hy, (congrArg (_ * ·) (hg.part_eq t y z).symm).trans_ne hne, rfl⟩

/-- The parts of a map are determined. -/
theorem IsTriangular.unique (hf : IsTriangular e e' deg deg' r f f₀)
    (hg : IsTriangular e e' deg deg' r' f g₀) : f₀ = g₀ :=
  funext fun s => Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
    (hf.part_eq s x y).symm.trans (hg.part_eq s x y))

/-- A map that goes from every part to larger ones has parts. -/
theorem exists_isTriangular (hf : ∀ x y, f (Finsupp.single (e x) 1) (e' y) ≠ 0 →
    x.1 ≤ y.1 ∧ deg' (e' y) = deg (e x) + r) : ∃ f₀, IsTriangular e e' deg deg' r f f₀ := by
  have hi (s) : Injective fun y => e' ⟨s, y⟩ := e'.injective.comp sigma_mk_injective
  exact ⟨fun s => Finsupp.lcomapDomain _ (hi s) ∘ₗ f ∘ₗ Finsupp.lmapDomain K K fun x => e ⟨s, x⟩,
    hf, fun s x y => by simp⟩

end Parts

variable {K : Type*} [Field K] {P : Diagram.PD} {I I' : P.State → Type*} {G G' : Type*}

/-- The complex `d` has the parts `d₀` over the states of the diagram, whose cohomology has the
cocycles `z` of the labellings of the circles as bases.  The maps over the edges of the cube are not
zero in cohomology. -/
structure IsStateComplex (o : P.Orientation) (e : (Σ s, I s) ≃ G) (deg : G → ℤ) (n : ℤ)
    (d : Module.End K (G →₀ K)) (d₀ : ∀ s, Module.End K (I s →₀ K))
    (z : ∀ s, (P.Circle s → Bool) → I s →₀ K) : Prop where
  isTriangular : IsTriangular e e deg deg 1 d d₀
  map_map : ∀ v, d (d v) = 0
  isCocycleBasis : ∀ s, IsCocycleBasis (d₀ s) (z s)
  degree_eq : ∀ s ℓ x, z s ℓ x ≠ 0 → deg (e ⟨s, x⟩) = (stateGrade o ⟨s, ℓ⟩).2 + n
  exists_edge_ne : ∀ s k, s k = false → ∃ ℓ, ∀ u, ∃ y,
    d ((z s ℓ).mapDomain fun x => e ⟨s, x⟩) (e ⟨update s k true, y⟩) ≠ d₀ _ u y

/-- The operator `X` with the parts `X₀` commutes with the differential `d`.  Up to the sign `ε` it
changes the label of the circle through the edge `a`. -/
structure IsCircleDot (e : (Σ s, I s) ≃ G) (deg : G → ℤ) (d : Module.End K (G →₀ K))
    (d₀ : ∀ s, Module.End K (I s →₀ K)) (z : ∀ s, (P.Circle s → Bool) → I s →₀ K) (a : P.Edge)
    (ε : K) (X : Module.End K (G →₀ K)) (X₀ : ∀ s, Module.End K (I s →₀ K)) : Prop where
  isTriangular : IsTriangular e e deg deg 2 X X₀
  map_map : ∀ v, X (d v) = d (X v)
  exists_eq : ∀ s ℓ, ∃ u, (ε • X₀ s) (z s ℓ) =
    (if ℓ (P.circleOf s a) = false then z s (update ℓ (P.circleOf s a) true) else 0) + d₀ s u

variable [Finite (Σ s, I s)] [Finite (Σ s, I' s)] {o : P.Orientation} {e : (Σ s, I s) ≃ G}
  {e' : (Σ s, I' s) ≃ G'} {deg : G → ℤ} {deg' : G' → ℤ} {n n' : ℤ} {d : Module.End K (G →₀ K)}
  {d' : Module.End K (G' →₀ K)} {d₀ : ∀ s, Module.End K (I s →₀ K)}
  {d₀' : ∀ s, Module.End K (I' s →₀ K)} {z : ∀ s, (P.Circle s → Bool) → I s →₀ K}
  {z' : ∀ s, (P.Circle s → Bool) → I' s →₀ K} {φ b : (G →₀ K) →ₗ[K] (G' →₀ K)}
  {φ₀ b₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)}
  {C : ∀ s, ℤ → Submodule K (I s →₀ K)} {C' : ∀ s, ℤ → Submodule K (I' s →₀ K)}

/-- **The complex over the states has Khovanov homology.** -/
theorem IsStateComplex.nonempty_gradedCohomology_equiv [CharZero K]
    (h : IsStateComplex o e deg n d d₀ z) (h' : IsStateComplex o e' deg' n' d' d₀' z')
    (hφ : IsTriangular e e' deg deg' 0 φ φ₀) (hφd : d' ∘ₗ φ + φ ∘ₗ d = 0)
    (hφ₀ : ∀ s, EmbedsCohomology (d₀ s) (C s) (d₀' s) (C' s) (φ₀ s))
    (hb : IsTriangular e e' deg deg' 0 b b₀) (hbd : d' ∘ₗ b + b ∘ₗ d = 0) {ι : Type*}
    {a : ι → P.Edge} (ha : Surjective a) {ε : ι → K} {X : ι → Module.End K (G →₀ K)}
    {X₀ : ι → ∀ s, Module.End K (I s →₀ K)} {X' : ι → Module.End K (G' →₀ K)}
    {X₀' : ι → ∀ s, Module.End K (I' s →₀ K)}
    (hX : ∀ p, IsCircleDot e deg d d₀ z (a p) (ε p) (X p) (X₀ p))
    (hX' : ∀ p, IsCircleDot e' deg' d' d₀' z' (a p) (ε p) (X' p) (X₀' p))
    (hφX : ∀ p s v, d₀ s v = 0 → φ₀ s (X₀ p s v) - X₀' p s (φ₀ s v) ∈ LinearMap.range (d₀' s))
    {w : K} (hw : w ≠ 0) (hbX : ∀ p s v, d₀ s v = 0 →
      b₀ s (X₀ p s v) - X₀' p s (b₀ s v) - w • φ₀ s (X₀ p s v) ∈ LinearMap.range (d₀' s)) (k : ℤ) :
    Nonempty (gradedCohomology d (fun i => Finsupp.supported K K {x | deg x = i}) (k + n) ≃ₗ[K]
      ⨁ i : ℤ, homology K P o i (i - k)) := by
  choose p hp using ha
  have hd {f : (G →₀ K) →ₗ[K] (G' →₀ K)} (hf : d' ∘ₗ f + f ∘ₗ d = 0) (v) : f (d v) = (-d') (f v) :=
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun hf v)
  have hr {s} {u : I' s →₀ K} (hu : u ∈ LinearMap.range (d₀' s)) : ∃ v, u = (-d₀' s) v := by
    obtain ⟨v, rfl⟩ := hu
    exact ⟨-v, by simp⟩
  refine nonempty_gradedCohomology_equiv_of_states (X := fun a => ε (p a) • X (p a))
    (X₀ := fun a s => ε (p a) • X₀ (p a) s) (X₀' := fun a s => ε (p a) • X₀' (p a) s)
    h.isTriangular h.map_map h'.isTriangular.neg (fun v => by simp [h'.map_map]) h.isCocycleBasis
    h.degree_eq hφ (hd hφd) (fun s => ((h.isCocycleBasis s).map (hφ₀ s) (h'.isCocycleBasis s)).neg)
    hb (hd hbd) (fun a => (hX (p a)).isTriangular.smul _) (fun a v => ?_) (fun a s v => ?_)
    (fun a s ℓ => ?_) (fun a s ℓ => ?_) hw (fun a s ℓ => ?_) h.exists_edge_ne k
  · simp only [LinearMap.smul_apply, (hX (p a)).map_map, map_smul]
  · have h1 := (hX' (p a)).isTriangular.comp h'.isTriangular
    rw [LinearMap.ext (f := X' (p a) ∘ₗ d') (g := d' ∘ₗ X' (p a)) (hX' (p a)).map_map] at h1
    have h1 : X₀' (p a) s (d₀' s v) = d₀' s (X₀' (p a) s v) := LinearMap.congr_fun
      (congrFun (h1.unique (h'.isTriangular.comp (hX' (p a)).isTriangular)) s) v
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_neg, map_smul, h1, smul_neg]
  · obtain ⟨u, hu⟩ := (hX (p a)).exists_eq s ℓ
    rw [hp] at hu
    exact ⟨u, hu⟩
  · obtain ⟨u, hu⟩ := hr (hφX (p a) s _ ((h.isCocycleBasis s).map_eq_zero ℓ))
    refine ⟨ε (p a) • u, ?_⟩
    rw [map_smul, ← hu, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_sub]
  · obtain ⟨u, hu⟩ := hr (hbX (p a) s _ ((h.isCocycleBasis s).map_eq_zero ℓ))
    refine ⟨ε (p a) • u, ?_⟩
    rw [map_smul, ← hu, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, smul_sub,
      smul_sub, smul_comm w]
    abel

end SymplecticKhovanov
