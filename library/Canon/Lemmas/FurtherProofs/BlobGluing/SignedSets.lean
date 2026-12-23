/-
The complex of signed tuples as a complex of chains on finite sets.
-/
import Canon.StatementNotions.SignedTuples
import Canon.Lemmas.FurtherProofs.BlobGluing.TupleChains

/-!
# Signed tuples with coefficients in a functor as chains on finite sets

Let the modules `V S` of a functor on finite sets embed compatibly in a module `L`.  Then the chains
of signed tuples with coefficients in `V` are the chains on finite sets with coefficients in the
images of the `V S`.

## Main definitions

* `FurtherProofs.BlobGluing.toSets`: from signed tuples to chains on finite sets.

## Main results

* `FurtherProofs.BlobGluing.toSets_injective`, `FurtherProofs.BlobGluing.range_toSets`
* `FurtherProofs.BlobGluing.setDiff_toSets`
-/

open CategoryTheory Opposite PLBlob.SignedTuples

universe u v w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {k : Type w} [CommRing k] {β : Type v} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {L : Type*}
  [AddCommGroup L] [Module k L] {γ : Type*} [LinearOrder γ] (f : β ≃ γ)
  {ι : ∀ S : Finset β, V.obj (op S) →ₗ[k] L}
  (hι : ∀ {S T : Finset β} (h : T ⊆ S) (x : V.obj (op S)), ι T (res V h x) = ι S x)

/-- From signed tuples to chains on finite sets. -/
def toSets (m : ℕ) : Chains V m →ₗ[k] (Finset γ →₀ L) :=
  lift (fun B => addTuple k L (fun i => f (B i)) ∘ₗ Finsupp.lsingle ∅ ∘ₗ ι (entries B))
    fun B σ x => by
      simp only [LinearMap.comp_apply, hι]
      exact addTuple_perm (fun i => f (B i)) σ (Finsupp.single ∅ (ι (entries B) x))

theorem toSets_gen {m : ℕ} (B : Fin m ↪ β) {S : Finset β} (h : entries B ⊆ S)
    (x : V.obj (op S)) : toSets f hι m (gen V B h x) =
      addTuple k L (fun i => f (B i)) (Finsupp.single ∅ (ι S x)) := by
  rw [toSets, lift_gen, LinearMap.comp_apply, LinearMap.comp_apply, hι]
  rfl

/-- The differentials agree. -/
theorem setDiff_toSets {m : ℕ} (z : Chains V (m + 1)) :
    setDiff k L (toSets f hι (m + 1) z) = toSets f hι m (boundary V m z) := by
  suffices h : setDiff k L ∘ₗ toSets f hι (m + 1) = toSets f hι m ∘ₗ boundary V m from congr($h z)
  refine hom_ext fun B x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toSets_gen, boundary_gen, map_sum,
    setDiff_addTuple (by simp [setDiff_single])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, toSets_gen, ← Int.cast_smul_eq_zsmul k]
  simp

/-- The set of a tuple, with its sign. -/
theorem exists_toSets_gen {m : ℕ} (B : Fin m ↪ β) : ∃ ε : ℤˣ, ∀ {S : Finset β}
    (h : entries B ⊆ S) (x : V.obj (op S)), toSets f hι m (gen V B h x) =
      (ε : ℤ) • Finsupp.single ((entries B).map f.toEmbedding) (ι S x) := by
  obtain ⟨ε, hε⟩ := exists_addTuple_single (R := k) (L := L) (B.trans f.toEmbedding)
  refine ⟨ε, fun h x => (toSets_gen f hι B h x).trans ((hε _).trans ?_)⟩
  rw [Finset.map_map]

/-- A tuple with the entries of `S`. -/
def listing {m : ℕ} (S : {S : Finset β // S.card = m}) : Fin m ↪ β :=
  (S.1.equivFinOfCardEq S.2).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem entries_listing {m : ℕ} (S : {S : Finset β // S.card = m}) : entries (listing S) = S.1 := by
  ext b
  simp only [listing, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ ((S.1.equivFinOfCardEq S.2).symm i).2,
    fun hb => ⟨S.1.equivFinOfCardEq S.2 ⟨b, hb⟩, by simp⟩⟩

variable (V) in
/-- The chains as sums over the finite sets, each in one order. -/
def ofSets (m : ℕ) : (DirectSum {S : Finset β // S.card = m} fun S => V.obj (op S.1)) →ₗ[k]
    Chains V m := by
  classical
  exact DirectSum.toModule k _ _ fun S => gen V (listing S) (entries_listing S).subset

theorem ofSets_surjective (m : ℕ) : Function.Surjective (ofSets V m) := by
  classical
  rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range (ofSets V m)),
    LinearMap.ker_eq_top]
  refine hom_ext fun B x => ?_
  rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let S : {S : Finset β // S.card = m} := ⟨entries B, by simp⟩
  have hB : ∀ i, B i ∈ S.1 := fun i => Finset.mem_map_of_mem B (Finset.mem_univ i)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective (fun i => S.1.equivFinOfCardEq S.2 ⟨B i, hB i⟩)
    (Finite.injective_iff_bijective.1 fun i j h =>
      B.injective (congrArg Subtype.val ((S.1.equivFinOfCardEq S.2).injective h)))
  have hσ : reorder (listing S) σ = B := DFunLike.ext _ _ fun i => by
    simp [listing, σ]
  refine ⟨DirectSum.lof k _ _ S ((Equiv.Perm.sign σ : ℤ) • x), ?_⟩
  rw [ofSets, DirectSum.toModule_lof, map_zsmul,
    ← gen_reorder V (listing S) σ (entries_listing S).subset x]
  exact gen_congr V hσ _ _ x

theorem toSets_ofSets {m : ℕ} (S : {S : Finset β // S.card = m}) : ∃ ε : ℤˣ,
    ∀ y, toSets f hι m (ofSets V m y) (S.1.map f.toEmbedding) = (ε : ℤ) • ι S.1 (y S) := by
  classical
  obtain ⟨ε, hε⟩ := exists_toSets_gen f hι (listing S)
  refine ⟨ε, fun y => ?_⟩
  suffices h : Finsupp.lapply (S.1.map f.toEmbedding) ∘ₗ toSets f hι m ∘ₗ ofSets V m =
      (ε : ℤ) • ι S.1 ∘ₗ DirectSum.component k _ _ S from congr($h y)
  refine DirectSum.linearMap_ext k fun T => LinearMap.ext fun x => ?_
  obtain ⟨ε', hε'⟩ := exists_toSets_gen f hι (listing T)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ofSets, DirectSum.toModule_lof,
    DirectSum.component.of, Finsupp.lapply_apply]
  rcases eq_or_ne T S with rfl | hne
  · rw [hε, entries_listing]
    simp
  · rw [hε', entries_listing]
    have : S.1.map f.toEmbedding ≠ T.1.map f.toEmbedding := fun h =>
      hne (Subtype.ext (Finset.map_injective _ h).symm)
    simp [Finsupp.single_eq_of_ne this, hne]

/-- Every chain is a sum over the finite sets, each in some order. -/
theorem toSets_injective (hinj : ∀ S, Function.Injective (ι S)) (m : ℕ) :
    Function.Injective (toSets f hι m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨y, rfl⟩ := ofSets_surjective m z
  suffices h : y = 0 by rw [h, map_zero]
  ext S
  obtain ⟨ε, hε⟩ := toSets_ofSets f hι S
  have h := hε y
  rw [hz, Finsupp.zero_apply] at h
  refine hinj S.1 ((?_ : ι S.1 (y S) = 0).trans (map_zero _).symm)
  rw [← one_smul ℤ (ι S.1 (y S)), ← Int.units_coe_mul_self ε, mul_smul, ← h, smul_zero]

theorem range_toSets (m : ℕ) : LinearMap.range (toSets f hι m) =
    chainsOn {S | S.card = m} fun S => LinearMap.range (ι (S.map f.symm.toEmbedding)) := by
  have hmap : ∀ S : Finset β, (S.map f.toEmbedding).map f.symm.toEmbedding = S := fun S => by
    rw [Finset.map_map]
    convert Finset.map_refl
    ext b
    simp
  have hmap' : ∀ S : Finset γ, (S.map f.symm.toEmbedding).map f.toEmbedding = S := fun S => by
    rw [Finset.map_map]
    convert Finset.map_refl
    ext b
    simp
  refine le_antisymm ?_ fun z hz => ?_
  · rw [← Submodule.ker_mkQ (chainsOn _ _), LinearMap.range_le_ker_iff]
    refine hom_ext fun B x => ?_
    obtain ⟨ε, hε⟩ := exists_toSets_gen f hι B
    rw [LinearMap.comp_apply, hε, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine zsmul_mem (single_mem_chainsOn (Q := {S : Finset γ | S.card = m}) (by simp) ?_) _
    rw [hmap]
    exact ⟨x, rfl⟩
  · refine map_mem_of_mem_chainsOn (f := LinearMap.id) (fun S hS x hx => ?_) hz
    obtain ⟨x, rfl⟩ := hx
    let S' : {S : Finset β // S.card = m} :=
      ⟨S.map f.symm.toEmbedding, (Finset.card_map _).trans hS⟩
    obtain ⟨ε, hε⟩ := exists_toSets_gen f hι (listing S')
    refine ⟨gen V (listing S') (entries_listing S').subset ((ε : ℤ) • x), ?_⟩
    rw [hε, entries_listing, hmap', map_zsmul, LinearMap.id_apply, ← Finsupp.smul_single, smul_smul,
      Int.units_coe_mul_self, one_smul]

end FurtherProofs.BlobGluing

end
