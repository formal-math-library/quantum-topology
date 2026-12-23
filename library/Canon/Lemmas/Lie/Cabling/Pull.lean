import Canon.Lemmas.Lie.Cabling

/-!
# Cabling maps of tensor powers of the universal enveloping algebra: functoriality and commutation

The cabling maps `UniversalEnvelopingAlgebra.pull` compose like the partial maps of index types
that they are attached to; elements cabled along partial maps with disjoint supports commute
(locality), and an element cabled along `f` commutes with an invariant element placed on factors
that all lie over one factor of the source of `f` (sliding).  The cabling maps preserve
invariants and commute with the maps induced by homomorphisms of Lie algebras.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Generators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subalgebra of the tensor power of `U(g)` indexed by `ι` that contains every element of `g`
placed in every factor is the whole algebra. -/
theorem mem_of_forall_legAt (C : Subalgebra k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))
    (h : ∀ (i : ι) (x : g), legAt k g ι i x ∈ C)
    (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) : a ∈ C := by
  have h1 := PiTensorProduct.algHom_mem_of_forall_single
    (AlgHom.id k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) C
    (fun i b => algHom_mem_of_forall_ι
      ((AlgHom.id k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).comp
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i)) C (fun x => h i x) b) a
  exact h1

variable {k g} in
/-- Two algebra homomorphisms out of the tensor power of `U(g)` indexed by `ι` that agree on
every element of `g` placed in every factor are equal. -/
theorem algHom_ext_legAt {S : Type*} [Semiring S] [Algebra k S]
    {F G : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k] S}
    (h : ∀ (i : ι) (x : g), F (legAt k g ι i x) = G (legAt k g ι i x)) : F = G :=
  AlgHom.ext fun a => mem_of_forall_legAt k g (AlgHom.equalizer F G) h a

end Generators

section Functoriality

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

omit [Fintype ι] in
/-- A sum over the fibres of the members of a fibre is the sum over the fibre of the composite
partial map. -/
theorem sum_fibre_fibre {M : Type*} [AddCommMonoid M] (f : κ → Option ι) (e : μ → Option κ)
    (j : ι) (L : μ → M) :
    ∑ i ∈ Finset.univ.filter (f · = some j), ∑ c ∈ Finset.univ.filter (e · = some i), L c =
      ∑ c ∈ Finset.univ.filter (fun c => (e c).bind f = some j), L c := by
  have h : Finset.univ.filter (fun c => (e c).bind f = some j) =
      (Finset.univ.filter (f · = some j)).biUnion
        (fun i => Finset.univ.filter (e · = some i)) := by
    ext c
    simp [Option.bind_eq_some_iff, and_comm]
  rw [h, Finset.sum_biUnion]
  intro i _ i' _ hii'
  exact Finset.disjoint_filter.mpr fun c _ h1 h2 => hii' (Option.some.inj (h1.symm.trans h2))

/-- Cabling maps compose like the partial maps of index types. -/
theorem pull_pull (f : κ → Option ι) (e : μ → Option κ)
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g e (pull k g f x) = pull k g (fun c => (e c).bind f) x := by
  have h : (pull k g e).comp (pull k g f) = pull k g (fun c => (e c).bind f) := by
    refine algHom_ext_legAt fun j z => ?_
    rw [AlgHom.comp_apply, pull_legAt, map_sum, pull_legAt, ← sum_fibre_fibre]
    exact Finset.sum_congr rfl fun i _ => pull_legAt k g e i z
  exact DFunLike.congr_fun h x

/-- The cabling map of the identity is the identity. -/
theorem pull_some (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g (some : ι → Option ι) x = x := by
  have h : pull k g (some : ι → Option ι) =
      AlgHom.id k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) := by
    refine algHom_ext_legAt fun j z => ?_
    rw [pull_legAt, AlgHom.id_apply]
    have hfil : Finset.univ.filter (fun i : ι => some i = some j) = {j} := by
      ext i
      simp
    rw [hfil, Finset.sum_singleton]
  exact DFunLike.congr_fun h x

/-- The cabling map of a bijection `σ` of the index type, on a pure tensor: the factor `i` of the
result is the factor `σ i` of the pure tensor. -/
theorem pull_equiv_tprod (σ : κ ≃ ι) (a : ι → UniversalEnvelopingAlgebra k g) :
    pull k g (fun c => some (σ c)) (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (fun c => a (σ c)) := by
  let F₁ : (ι → UniversalEnvelopingAlgebra k g) →*
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g :=
    ((pull k g (fun c => some (σ c)) : _ →ₐ[k] _) : _ →* _).comp
      (PiTensorProduct.tprodMonoidHom k)
  let F₂ : (ι → UniversalEnvelopingAlgebra k g) →*
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g :=
    (PiTensorProduct.tprodMonoidHom k).comp
      (MonoidHom.pi fun c => Pi.evalMonoidHom (fun _ : ι => UniversalEnvelopingAlgebra k g) (σ c))
  have h : F₁ = F₂ := by
    refine MonoidHom.pi_ext fun j b => ?_
    have h1 : F₁ (Pi.mulSingle j b) = pull k g (fun c => some (σ c))
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : ι => UniversalEnvelopingAlgebra k g) j b) := rfl
    have h2 : F₂ (Pi.mulSingle j b) = PiTensorProduct.tprod k
        (fun c => (Pi.mulSingle j b : ι → UniversalEnvelopingAlgebra k g) (σ c)) := rfl
    have h3 : (fun c => (Pi.mulSingle j b : ι → UniversalEnvelopingAlgebra k g) (σ c)) =
        Pi.mulSingle (σ.symm j) b := by
      funext c
      by_cases hc : c = σ.symm j
      · subst hc
        simp
      · have hc' : σ c ≠ j := fun h => hc (by rw [← h, Equiv.symm_apply_apply])
        simp [hc, hc']
    have hfil : Finset.univ.filter (fun c => some (σ c) = some j) = {σ.symm j} := by
      ext c
      simp [Equiv.eq_symm_apply]
    have h4 : lift k (legSumOn k g κ {σ.symm j}) =
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : κ => UniversalEnvelopingAlgebra k g) (σ.symm j) := by
      refine hom_ext (R := k) (L := g) ?_
      ext z
      simp [legSumOn_apply, legAt_apply]
    rw [h1, h2, h3, pull_single, hfil, h4, PiTensorProduct.singleAlgHom_apply]
    rfl
  exact DFunLike.congr_fun h a

/-- An element that commutes with the cabled copies of the elements of `g` placed in the factors
commutes with every cabled element. -/
theorem commute_pull_of_forall_legAt (f : κ → Option ι)
    (w : ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)
    (h : ∀ (i : ι) (z : g), Commute w (pull k g f (legAt k g ι i z)))
    (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) : Commute w (pull k g f y) := by
  have h1 := mem_of_forall_legAt k g ((Subalgebra.centralizer k {w}).comap (pull k g f))
    (fun i z => by
      rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (h i z).eq) y
  rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at h1
  exact h1 w rfl

/-- An element of `g` placed in a factor outside the support of a partial map commutes with
every element cabled along this map. -/
theorem commute_legAt_pull_of_eq_none (e : μ → Option κ) {a : μ} (ha : e a = none) (z : g)
    (x : ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g) :
    Commute (legAt k g μ a z) (pull k g e x) := by
  refine commute_pull_of_forall_legAt k g e _ (fun j z' => ?_) x
  rw [pull_legAt]
  refine Commute.sum_right _ _ _ fun a' ha' => legAt_commute k g μ ?_ z z'
  rintro rfl
  rw [Finset.mem_filter, ha] at ha'
  exact Option.some_ne_none j ha'.2.symm

/-- Locality: elements cabled along partial maps with disjoint supports commute. -/
theorem commute_pull_pull_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none) (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (x : ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g) :
    Commute (pull k g f y) (pull k g e x) := by
  refine (commute_pull_of_forall_legAt k g f (pull k g e x) (fun i z => ?_) y).symm
  rw [pull_legAt]
  refine Commute.sum_right _ _ _ fun a ha => ?_
  have hfa : f a = some i := (Finset.mem_filter.mp ha).2
  have hea : e a = none := (h a).resolve_left (by rw [hfa]; exact Option.some_ne_none i)
  exact (commute_legAt_pull_of_eq_none k g e hea z x).symm

/-- The cabling map sends the sum of `z` placed in all factors to the sum of `z` placed in the
factors of the support of the partial map. -/
theorem pull_legSumOn_univ (e : μ → Option κ) (z : g) :
    pull k g e (legSumOn k g κ Finset.univ z) =
      ∑ a ∈ Finset.univ.filter (fun a => e a ≠ none), legAt k g μ a z := by
  have h : Finset.univ.filter (fun a => e a ≠ none) =
      (Finset.univ : Finset κ).biUnion (fun j => Finset.univ.filter (e · = some j)) := by
    ext a
    simp [Option.ne_none_iff_exists']
  rw [legSumOn_apply, map_sum, h, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun j _ => pull_legAt k g e j z
  · intro i _ i' _ hii'
    exact Finset.disjoint_filter.mpr fun c _ h1 h2 => hii' (Option.some.inj (h1.symm.trans h2))

/-- The sum of `z` placed in all factors is the cabled copy of such a sum, plus the sum of `z`
placed in the factors outside the support of the partial map. -/
theorem legSumOn_univ_eq_add (f : κ → Option ι) (z : g) :
    legSumOn k g κ Finset.univ z = pull k g f (legSumOn k g ι Finset.univ z) +
      ∑ a ∈ Finset.univ.filter (fun a => f a = none), legAt k g κ a z := by
  rw [pull_legSumOn_univ, legSumOn_apply, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => f a = none) _).symm

/-- An invariant element commutes with the sum of `z` placed in all factors. -/
theorem commute_legSumOn_univ_of_mem_invariantsOn
    {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} (hx : x ∈ invariantsOn k g ι) (z : g) :
    Commute (legSumOn k g ι Finset.univ z) x := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff] at hx
  exact hx _ ⟨z, rfl⟩

/-- The cabling maps preserve invariants. -/
theorem pull_mem_invariantsOn (f : κ → Option ι)
    {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} (hx : x ∈ invariantsOn k g ι) :
    pull k g f x ∈ invariantsOn k g κ := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨z, rfl⟩
  have h2 : Commute (pull k g f (legSumOn k g ι Finset.univ z)) (pull k g f x) :=
    (commute_legSumOn_univ_of_mem_invariantsOn k g hx z).map (pull k g f)
  have h3 : Commute (∑ a ∈ Finset.univ.filter (fun a => f a = none), legAt k g κ a z)
      (pull k g f x) :=
    Commute.sum_left _ _ _ fun a ha =>
      commute_legAt_pull_of_eq_none k g f (Finset.mem_filter.mp ha).2 z x
  rw [legSumOn_univ_eq_add k g f z]
  exact (h2.add_left h3).eq

/-- Sliding: an element cabled along `f` commutes with every invariant element placed, along `e`,
on factors that all lie over the one factor `j`. -/
theorem commute_pull_pull_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j) (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    {x : ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g} (hx : x ∈ invariantsOn k g κ) :
    Commute (pull k g f y) (pull k g e x) := by
  refine (commute_pull_of_forall_legAt k g f (pull k g e x) (fun i z => ?_) y).symm
  rw [pull_legAt]
  by_cases hij : i = j
  · subst hij
    have hsplit : ∑ a ∈ Finset.univ.filter (f · = some i), legAt k g μ a z =
        pull k g e (legSumOn k g κ Finset.univ z) +
          ∑ a ∈ (Finset.univ.filter (f · = some i)).filter (fun a => e a = none),
            legAt k g μ a z := by
      rw [pull_legSumOn_univ, add_comm, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (f · = some i)) (fun a => e a = none)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => h'.2, fun h' => ⟨h a h', h'⟩⟩
    rw [hsplit]
    refine Commute.add_right
      ((commute_legSumOn_univ_of_mem_invariantsOn k g hx z).map (pull k g e)).symm
      (Commute.sum_right _ _ _ fun a ha => ?_)
    exact (commute_legAt_pull_of_eq_none k g e (Finset.mem_filter.mp ha).2 z x).symm
  · refine Commute.sum_right _ _ _ fun a ha => ?_
    have hfa : f a = some i := (Finset.mem_filter.mp ha).2
    have hea : e a = none := by
      by_contra hne
      exact hij (Option.some.inj (hfa.symm.trans (h a hne)))
    exact (commute_legAt_pull_of_eq_none k g e hea z x).symm

variable {g} in
/-- The cabling maps commute with the maps induced by a homomorphism of Lie algebras. -/
theorem mapOn_pull {g' : Type v} [LieRing g'] [LieAlgebra k g'] (φ : g →ₗ⁅k⁆ g')
    (f : κ → Option ι) (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    mapOn k κ φ (pull k g f x) = pull k g' f (mapOn k ι φ x) := by
  have h : (mapOn k κ φ).comp (pull k g f) = (pull k g' f).comp (mapOn k ι φ) := by
    refine algHom_ext_legAt fun j z => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, pull_legAt, map_sum, mapOn_legAt, pull_legAt]
    exact Finset.sum_congr rfl fun a _ => mapOn_legAt k κ φ a z
  exact DFunLike.congr_fun h x

variable {g} in
/-- The maps induced by a homomorphism of Lie algebras preserve invariants when the homomorphism
is surjective. -/
theorem mapOn_mem_invariantsOn {g' : Type v} [LieRing g'] [LieAlgebra k g'] (φ : g →ₗ⁅k⁆ g')
    (hφ : Function.Surjective φ) {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g}
    (hx : x ∈ invariantsOn k g ι) : mapOn k ι φ x ∈ invariantsOn k g' ι := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨z', rfl⟩
  obtain ⟨z, rfl⟩ := hφ z'
  have h2 : mapOn k ι φ (legSumOn k g ι Finset.univ z) = legSumOn k g' ι Finset.univ (φ z) := by
    rw [legSumOn_apply, legSumOn_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => mapOn_legAt k ι φ a z
  rw [← h2]
  exact ((commute_legSumOn_univ_of_mem_invariantsOn k g hx z).map (mapOn k ι φ)).eq

end Functoriality

section Fin

/-- Leg notation is a cabling map. -/
theorem legs_eq_pull {m n : ℕ} (e : Fin m ↪ Fin n) (f : Fin n → Option (Fin m))
    (hf : ∀ i j, f i = some j ↔ e j = i) : legs k g e = pull k g f := by
  refine algHom_ext_legAt fun j z => ?_
  have hfil : Finset.univ.filter (fun i => f i = some j) = {e j} := by
    ext i
    simp [hf, eq_comm]
  rw [pull_legAt, hfil, Finset.sum_singleton, legAt_fin, legAt_fin, legs_apply_legι]

/-- The coproduct applied in a factor is a cabling map. -/
theorem comulAt_eq_pull {n : ℕ} (i : Fin n) :
    comulAt k g i = pull k g (fun a : Fin (n + 1) => some (i.predAbove a)) := rfl

/-- The counit applied in a factor is a cabling map. -/
theorem counitAt_eq_pull {n : ℕ} (i : Fin (n + 1)) :
    counitAt k g i = pull k g (fun a : Fin n => some (i.succAbove a)) := rfl

/-- Leg notation `a ↦ a₂₃` from the tensor square to the third tensor power. -/
theorem legs_succEmb_two :
    legs k g (Fin.succEmb 2) = pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Leg notation `a ↦ a₁₂` from the tensor square to the third tensor power. -/
theorem legs_castSuccEmb_two :
    legs k g (Fin.castSuccEmb (n := 2)) =
      pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Leg notation `a ↦ a₁₃` from the tensor square to the third tensor power. -/
theorem legs_succAboveEmb_one_two :
    legs k g (Fin.succAboveEmb (1 : Fin 3)) =
      pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Leg notation `a ↦ a₂₃₄` from the third to the fourth tensor power. -/
theorem legs_succEmb_three :
    legs k g (Fin.succEmb 3) =
      pull k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Leg notation `a ↦ a₁₂₃` from the third to the fourth tensor power. -/
theorem legs_castSuccEmb_three :
    legs k g (Fin.castSuccEmb (n := 3)) =
      pull k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- The coproduct in the first factor of the tensor square. -/
theorem comulAt_zero_two :
    comulAt k g (0 : Fin 2) = pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) := by
  rw [comulAt_eq_pull]
  exact congrArg (pull k g) (funext (by decide))

/-- The coproduct in the second factor of the tensor square. -/
theorem comulAt_one_two :
    comulAt k g (1 : Fin 2) = pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) := by
  rw [comulAt_eq_pull]
  exact congrArg (pull k g) (funext (by decide))

/-- The coproduct in the first factor of the third tensor power. -/
theorem comulAt_zero_three :
    comulAt k g (0 : Fin 3) =
      pull k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) := by
  rw [comulAt_eq_pull]
  exact congrArg (pull k g) (funext (by decide))

/-- The coproduct in the second factor of the third tensor power. -/
theorem comulAt_one_three :
    comulAt k g (1 : Fin 3) =
      pull k g (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) := by
  rw [comulAt_eq_pull]
  exact congrArg (pull k g) (funext (by decide))

/-- The coproduct in the third factor of the third tensor power. -/
theorem comulAt_two_three :
    comulAt k g (2 : Fin 3) =
      pull k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) := by
  rw [comulAt_eq_pull]
  exact congrArg (pull k g) (funext (by decide))

end Fin

end UniversalEnvelopingAlgebra
