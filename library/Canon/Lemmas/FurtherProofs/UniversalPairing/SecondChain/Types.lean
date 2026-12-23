/-
The types of fibre classes, seen from one torus.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Flats
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Solid

/-!
# Types of fibre classes

The stabiliser of a fibre class meets the other pieces of the group in flats.  In the group of a
closed three-manifold these are the boundary tori of a Seifert piece, up to those that lie at a
twisted bundle over the Klein bottle, which are normalised by more elements.  The type of the class
consists of the base and the exceptional fibres of a bordered Seifert group which is isomorphic to
the stabiliser, so that its boundary subgroups go to the boundary tori.  A basis of one torus whose
first vector is a fibre gives an orientation.

## Main definitions

* `UniversalPairing.IsPieceGroup`: the solid pieces and the stabilisers of the fibre classes.
* `UniversalPairing.boundaryFlats`: the boundary tori of a subgroup.
* `UniversalPairing.IsSeifertModel`: models of the stabiliser of a fibre class.
* `UniversalPairing.HasSeifertModel`: subgroups with a model of a given type.
* `UniversalPairing.HasSeifertType`: the type, seen from one torus.

## Main results

* `UniversalPairing.hasSeifertModel_map_iff`: injective homomorphisms respect models.
* `UniversalPairing.HasSeifertType.map`: isomorphisms keep the types.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- **The groups of the pieces**: the solid pieces and the stabilisers of the fibre classes. -/
def IsPieceGroup (K : Subgroup Γ) : Prop :=
  IsSolidPiece K ∨ ∃ d : PowerClass Γ, IsFibreClass d ∧ K = stabilizer Γ d

/-- **The boundary flats of a subgroup**: the flats in which it meets a piece, and those that are
normalised by an element outside of it. -/
def boundaryFlats (N : Subgroup Γ) : Set (Subgroup Γ) :=
  {F | IsFlat F ∧ F ≤ N ∧
    ((∃ K, IsPieceGroup K ∧ N ⊓ K = F) ∨ ¬ Subgroup.normalizer (F : Set Γ) ≤ N)}

/-- Isomorphisms keep the groups of the pieces. -/
theorem IsPieceGroup.map {K : Subgroup Γ} (h : IsPieceGroup K) (e : Γ ≃* Γ') :
    IsPieceGroup (K.map e.toMonoidHom) := by
  rcases h with h | ⟨d, hd, rfl⟩
  · exact .inl ((isSolidPiece_map_equiv_iff e).2 h)
  · exact .inr ⟨_, (isFibreClass_map_equiv_iff e).2 hd, (PowerClass.stabilizer_map_equiv e d).symm⟩

/-- Isomorphisms keep the boundary flats. -/
theorem map_mem_boundaryFlats {N F : Subgroup Γ} (h : F ∈ boundaryFlats N) (e : Γ ≃* Γ') :
    F.map e.toMonoidHom ∈ boundaryFlats (N.map e.toMonoidHom) := by
  refine ⟨h.1.map e, Subgroup.map_mono h.2.1, ?_⟩
  rcases h.2.2 with ⟨K, hK, rfl⟩ | h
  · exact .inl ⟨_, hK.map e, (Subgroup.map_inf _ _ _ e.injective).symm⟩
  · refine .inr fun h' => h ((Subgroup.map_le_map_iff_of_injective (f := e.toMonoidHom)
      e.injective).1 ((Subgroup.map_equiv_normalizer_eq F e).trans_le h'))

/-- Isomorphisms match the boundary flats. -/
theorem map_mem_boundaryFlats_iff (e : Γ ≃* Γ') {N F : Subgroup Γ} :
    F.map e.toMonoidHom ∈ boundaryFlats (N.map e.toMonoidHom) ↔ F ∈ boundaryFlats N := by
  refine ⟨fun h => ?_, fun h => map_mem_boundaryFlats h e⟩
  have h1 := map_mem_boundaryFlats h e.symm
  have h2 : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id Γ :=
    MonoidHom.ext e.symm_apply_apply
  rwa [Subgroup.map_map, Subgroup.map_map, h2, Subgroup.map_id, Subgroup.map_id] at h1

variable {ε : Bool} {g n r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **A model of the stabiliser of a class** with a set `𝒯` of subgroups: a bordered Seifert group,
embedded so that its fibre is in the class and its boundary subgroups are those in `𝒯`. -/
structure IsSeifertModel (𝒯 : Set (Subgroup Γ)) (e : BorderedGroup ε g n α β →* Γ) : Prop where
  injective : Injective e
  range_eq : e.range = stabilizer Γ (PowerClass.mk (e fibre))
  mem_iff (F : Subgroup Γ) : F ∈ 𝒯 ↔ ∃ j x,
    F = (peripheralSubgroup j).map (e.comp (MulAut.conj x).toMonoidHom)

variable (ε g α β) in
/-- The class of `t` has a model with base `(ε, g)` and exceptional fibres `(α, β)`, in which `t` is
the fibre and `u` is the circle of one boundary subgroup, up to the direction and to a twist. -/
def HasSeifertModel (𝒯 : Set (Subgroup Γ)) (t u : Γ) : Prop :=
  ∃ (n : ℕ) (e : BorderedGroup ε g n α β →* Γ), IsSeifertModel 𝒯 e ∧
    ∃ (j : Fin n) (s : ℤˣ) (k : ℤ), e (fibre ^ (s : ℤ)) = t ∧ e (periph j ^ (s : ℤ) * fibre ^ k) = u

variable (ε g α β) in
/-- **The type of a fibre class**, seen from the torus with the basis `t`, `u`. -/
def HasSeifertType (t u : Γ) : Prop :=
  IsFibreClass (.mk t) ∧
    HasSeifertModel ε g α β (boundaryFlats (stabilizer Γ (PowerClass.mk t))) t u

/-- The stabiliser of the image of a class, if it is in the image of the group. -/
theorem PowerClass.stabilizer_map {f : Γ →* Γ'} (hf : Injective f) {c : PowerClass Γ}
    (hc : stabilizer Γ' (c.map f) ≤ f.range) :
    stabilizer Γ' (c.map f) = (stabilizer Γ c).map f := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hc hx
    exact ⟨y, map_injective hf ((map_smul f y _).trans hx), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (map_smul f y c).symm.trans (congrArg (map f) hy)

/-- An injective homomorphism onto a group that contains the stabiliser of the class respects the
models. -/
theorem isSeifertModel_comp_iff {f : Γ →* Γ'} (hf : Injective f) {𝒯 : Set (Subgroup Γ')}
    (h𝒯 : ∀ F ∈ 𝒯, F ≤ f.range) {e : BorderedGroup ε g n α β →* Γ}
    (he : stabilizer Γ' (PowerClass.mk (f (e fibre))) ≤ f.range) :
    IsSeifertModel 𝒯 (f.comp e) ↔ IsSeifertModel (Subgroup.map f ⁻¹' 𝒯) e := by
  have hstab := PowerClass.stabilizer_map (c := .mk (e fibre)) hf he
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨.of_comp h1, Subgroup.map_injective hf ?_, fun F => (h3 _).trans ?_⟩
    · exact (MonoidHom.range_comp _ _).symm.trans (h2.trans hstab)
    · simp only [MonoidHom.comp_assoc, ← Subgroup.map_map _ f]
      exact exists₂_congr fun j x => (Subgroup.map_injective hf).eq_iff
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hf.comp h1, ?_, fun F => ?_⟩
    · exact (MonoidHom.range_comp _ _).trans ((congrArg _ h2).trans hstab.symm)
    · simp only [MonoidHom.comp_assoc, ← Subgroup.map_map _ f]
      constructor
      · intro hF
        obtain ⟨F, rfl⟩ : ∃ F₀ : Subgroup Γ, F₀.map f = F :=
          ⟨F.comap f, Subgroup.map_comap_eq_self (h𝒯 F hF)⟩
        obtain ⟨j, x, rfl⟩ := (h3 F).1 hF
        exact ⟨j, x, rfl⟩
      · rintro ⟨j, x, rfl⟩
        exact (h3 _).2 ⟨j, x, rfl⟩

/-- **Injective homomorphisms respect models**, if the stabiliser of the class is in the image. -/
theorem hasSeifertModel_map_iff {f : Γ →* Γ'} (hf : Injective f) {𝒯 : Set (Subgroup Γ')}
    (h𝒯 : ∀ F ∈ 𝒯, F ≤ f.range) {t u : Γ} (ht : stabilizer Γ' (PowerClass.mk (f t)) ≤ f.range) :
    HasSeifertModel ε g α β 𝒯 (f t) (f u) ↔
      HasSeifertModel ε g α β (Subgroup.map f ⁻¹' 𝒯) t u := by
  have hmk : ∀ {n} (e : BorderedGroup ε g n α β →* Γ') (s : ℤˣ),
      PowerClass.mk (e (fibre ^ (s : ℤ))) = .mk (e fibre) := fun e s => by
    rw [map_zpow, PowerClass.mk_zpow _ s.ne_zero]
  constructor
  · rintro ⟨n, e, he, j, s, k, h1, h2⟩
    have ht' := ht
    rw [← h1, hmk] at ht'
    obtain ⟨e, rfl⟩ : ∃ e₀ : BorderedGroup ε g n α β →* Γ, f.comp e₀ = e := by
      refine ⟨(MonoidHom.ofInjective hf).symm.toMonoidHom.comp
        (e.codRestrict f.range fun x => ht' (he.range_eq ▸ ⟨x, rfl⟩)), MonoidHom.ext fun x => ?_⟩
      exact congrArg Subtype.val ((MonoidHom.ofInjective hf).apply_symm_apply _)
    obtain rfl := hf h1
    obtain rfl := hf h2
    exact ⟨n, e, (isSeifertModel_comp_iff hf h𝒯 ht').1 he, j, s, k, rfl, rfl⟩
  · rintro ⟨n, e, he, j, s, k, rfl, rfl⟩
    have ht' := (congrArg (stabilizer Γ') (hmk (f.comp e) s)).ge.trans ht
    exact ⟨n, f.comp e, (isSeifertModel_comp_iff hf h𝒯 ht').2 he, j, s, k, rfl, rfl⟩

/-- Isomorphisms keep the types. -/
theorem HasSeifertType.map {t u : Γ} (h : HasSeifertType ε g α β t u) (f : Γ ≃* Γ') :
    HasSeifertType ε g α β (f t) (f u) := by
  have hr : f.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.2 f.surjective
  refine ⟨(isFibreClass_map_equiv_iff f).2 h.1, (hasSeifertModel_map_iff (f := f.toMonoidHom)
    f.injective (fun F _ => hr ▸ le_top) (hr ▸ le_top)).2 ?_⟩
  convert h.2 using 1
  refine Set.ext fun F => ?_
  rw [← map_mem_boundaryFlats_iff f, ← PowerClass.stabilizer_map_equiv]
  rfl

end UniversalPairing
