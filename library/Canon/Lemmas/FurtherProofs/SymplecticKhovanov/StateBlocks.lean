/-
Complexes with parts for the states of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.BlockCube

/-!
# Complexes with parts

Let the generators of a complex be sorted by the states of a diagram, and let there be a complex for
every state, the part of the whole complex over this state.  If every part has a basis of labellings
of the circles, and if the other conditions for a complex with blocks hold part by part, then the
complex has Khovanov homology.

## Main definitions

* `SymplecticKhovanov.IsTriangular e e' deg deg' r f f₀`: the map `f` has the parts `f₀ s` and goes
  from every part to larger ones.
* `SymplecticKhovanov.IsCocycleBasis d z`: the cocycles `z` are a basis of the cohomology.

## Main results

* `SymplecticKhovanov.nonempty_gradedCohomology_equiv_of_states`
-/

open scoped DirectSum
open EmbeddedKahler KhovanovB Function FurtherProofs.SymplecticKhovanov

noncomputable section

namespace SymplecticKhovanov

/-! ### Functions on a set with parts -/

namespace Parts

variable {K S : Type*} [Field K] {I I' : S → Type*} [Finite (Σ s, I s)] {G G' : Type*}

/-- The part of a function over `s`. -/
def part (s : S) : ((Σ s, I s) → K) →ₗ[K] (I s →₀ K) :=
  have : Finite (I s) := Finite.of_injective (Sigma.mk s) sigma_mk_injective
  (Finsupp.linearEquivFunOnFinite K K (I s)).symm ∘ₗ LinearMap.funLeft K K (Sigma.mk s)

theorem part_apply (v : (Σ s, I s) → K) (s : S) (x : I s) : part s v x = v ⟨s, x⟩ := rfl

omit [Finite (Σ s, I s)] in
/-- The function whose only part is `v`. -/
def ofPart (s : S) : (I s →₀ K) →ₗ[K] ((Σ s, I s) → K) :=
  Finsupp.lcoeFun ∘ₗ Finsupp.lmapDomain K K (Sigma.mk s)

theorem part_ofPart (s : S) (v : I s →₀ K) : part s (ofPart s v) = v := by
  ext x
  exact Finsupp.mapDomain_apply sigma_mk_injective v x

theorem part_ofPart_of_ne {s s' : S} (h : s ≠ s') (v : I s →₀ K) : part s' (ofPart s v) = 0 := by
  ext x
  refine Finsupp.mapDomain_of_notMem_range v (⟨s', x⟩ : Σ s, I s) ?_
  rintro ⟨y, hy⟩
  exact h (congrArg Sigma.fst hy)

omit [Finite (Σ s, I s)] in
theorem ofPart_single [DecidableEq (Σ s, I s)] (s : S) (x : I s) (c : K) :
    ofPart s (Finsupp.single x c) = Pi.single ⟨s, x⟩ c := by
  change ⇑(Finsupp.mapDomain (Sigma.mk s) (Finsupp.single x c)) = _
  rw [Finsupp.mapDomain_single, Finsupp.single_eq_pi_single]

/-- The map with the parts `f s`. -/
def sumMap (f : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)) : ((Σ s, I s) → K) →ₗ[K] ((Σ s, I' s) → K) :=
  LinearMap.pi fun y => Finsupp.lapply y.2 ∘ₗ f y.1 ∘ₗ part y.1

theorem sumMap_apply (f : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)) (v : (Σ s, I s) → K)
    (s : S) (y : I' s) : sumMap f v ⟨s, y⟩ = f s (part s v) y := rfl

/-- Functions with the same parts are equal. -/
theorem ext_part {v w : (Σ s, I s) → K} (h : ∀ s, part s v = part s w) : v = w :=
  funext fun x => DFunLike.congr_fun (h x.1) x.2

theorem part_sumMap [Finite (Σ s, I' s)] (f : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K))
    (v : (Σ s, I s) → K) (s : S) : part s (sumMap f v) = f s (part s v) :=
  Finsupp.ext fun _ => rfl

theorem sumMap_ofPart [Finite (Σ s, I' s)] (f : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)) (s : S)
    (v : I s →₀ K) : sumMap f (ofPart s v) = ofPart s (f s v) := ext_part fun s' => by
  rw [part_sumMap]
  by_cases h : s = s'
  · subst h
    rw [part_ofPart, part_ofPart]
  · rw [part_ofPart_of_ne h, part_ofPart_of_ne h, map_zero]

/-- The values of a function on a set with parts. -/
def partValues (e : (Σ s, I s) ≃ G) : (G →₀ K) ≃ₗ[K] ((Σ s, I s) → K) :=
  (Finsupp.domLCongr e.symm).trans (Finsupp.linearEquivFunOnFinite K K _)

theorem partValues_apply (e : (Σ s, I s) ≃ G) (v : G →₀ K) (x : Σ s, I s) :
    partValues e v x = v (e x) := by
  simp [partValues]

theorem partValues_symm_single [DecidableEq (Σ s, I s)] (e : (Σ s, I s) ≃ G) (x : Σ s, I s)
    (c : K) : (partValues e).symm (Pi.single x c) = Finsupp.single (e x) c := by
  simp [partValues]

theorem partValues_symm_ofPart (e : (Σ s, I s) ≃ G) (s : S) (v : I s →₀ K) :
    (partValues e).symm (ofPart s v) = v.mapDomain fun x => e ⟨s, x⟩ := by
  refine ((partValues e).symm_apply_eq).2 (funext fun x => ?_)
  rw [partValues_apply, show (fun x => e ⟨s, x⟩) = e ∘ Sigma.mk s from rfl, Finsupp.mapDomain_comp,
    Finsupp.mapDomain_apply e.injective]
  rfl

/-- The map `f` on the values. -/
def onParts [Finite (Σ s, I' s)] (e : (Σ s, I s) ≃ G) (e' : (Σ s, I' s) ≃ G')
    (f : (G →₀ K) →ₗ[K] (G' →₀ K)) : ((Σ s, I s) → K) →ₗ[K] ((Σ s, I' s) → K) :=
  (partValues e').toLinearMap ∘ₗ f ∘ₗ (partValues e).symm.toLinearMap

theorem onParts_comp {I'' : S → Type*} {G'' : Type*} [Finite (Σ s, I' s)] [Finite (Σ s, I'' s)]
    {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'} {e'' : (Σ s, I'' s) ≃ G''}
    (g : (G' →₀ K) →ₗ[K] (G'' →₀ K)) (f : (G →₀ K) →ₗ[K] (G' →₀ K)) (v : (Σ s, I s) → K) :
    onParts e' e'' g (onParts e e' f v) = onParts e e'' (g ∘ₗ f) v := by
  simp [onParts]

theorem onParts_zero [Finite (Σ s, I' s)] {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'}
    (v : (Σ s, I s) → K) : onParts e e' 0 v = 0 := by
  simp [onParts]

end Parts

open Parts

/-- The map `f` of degree `r` goes from every part to larger ones; `f₀ s` is its part over `s`. -/
structure IsTriangular {K S : Type*} [Field K] [PartialOrder S] {I I' : S → Type*} {G G' : Type*}
    (e : (Σ s, I s) ≃ G) (e' : (Σ s, I' s) ≃ G') (deg : G → ℤ) (deg' : G' → ℤ) (r : ℤ)
    (f : (G →₀ K) →ₗ[K] (G' →₀ K)) (f₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)) : Prop where
  entries : ∀ x y, f (Finsupp.single (e x) 1) (e' y) ≠ 0 → x.1 ≤ y.1 ∧ deg' (e' y) = deg (e x) + r
  part_eq : ∀ s x y, f (Finsupp.single (e ⟨s, x⟩) 1) (e' ⟨s, y⟩) = f₀ s (Finsupp.single x 1) y

section Triangular

variable {K S : Type*} [Field K] [PartialOrder S] {I I' : S → Type*} [Finite (Σ s, I s)]
  [Finite (Σ s, I' s)] {G G' : Type*} {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'} {deg : G → ℤ}
  {deg' : G' → ℤ} {r : ℤ} {f : (G →₀ K) →ₗ[K] (G' →₀ K)} {f₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)}

theorem IsTriangular.isBlockMap [DecidableEq (Σ s, I s)] (h : IsTriangular e e' deg deg' r f f₀)
    (n : ℤ) : IsBlockMap (fun x : Σ s, I s => (x.1, deg (e x) - n))
      (fun y : Σ s, I' s => (y.1, deg' (e' y) - n)) r
        (onParts e e' f) (sumMap f₀) := by
  have h1 : ∀ x y, onParts e e' f (Pi.single x 1) y = f (Finsupp.single (e x) 1) (e' y) :=
      fun x y => by
    change partValues e' (f ((partValues e).symm (Pi.single x 1))) y = _
    rw [partValues_symm_single, partValues_apply]
  have h2 : ∀ (x : Σ s, I s) (y : Σ s, I' s), x.1 ≠ y.1 → sumMap f₀ (Pi.single x (1 : K)) y = 0 :=
    fun x y hxy => by
      obtain ⟨s, x⟩ := x
      obtain ⟨s', y⟩ := y
      rw [← ofPart_single, sumMap_apply, part_ofPart_of_ne hxy, map_zero, Finsupp.zero_apply]
  have h3 : ∀ s x y, sumMap f₀ (Pi.single ⟨s, x⟩ (1 : K)) ⟨s, y⟩ =
      f (Finsupp.single (e ⟨s, x⟩) 1) (e' ⟨s, y⟩) := fun s x y => by
    rw [← ofPart_single, sumMap_apply, part_ofPart, h.part_eq]
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have h4 : x.1 = y.1 := by_contra fun h4 => hxy (h2 x y h4)
    obtain ⟨s, x⟩ := x
    obtain ⟨s', y⟩ := y
    obtain rfl : s = s' := h4
    rw [h3] at hxy
    exact ⟨rfl, by linarith [(h.entries _ _ hxy).2]⟩
  · rw [LinearMap.sub_apply, Pi.sub_apply, h1] at hxy
    have h4 : x.1 ≠ y.1 := fun h4 => by
      obtain ⟨s, x⟩ := x
      obtain ⟨s', y⟩ := y
      obtain rfl : s = s' := h4
      rw [h3, sub_self] at hxy
      exact hxy rfl
    rw [h2 x y h4, sub_zero] at hxy
    have h5 := h.entries x y hxy
    exact ⟨lt_of_le_of_ne h5.1 h4, by linarith [h5.2]⟩

end Triangular

/-- The cocycles `z` are a basis of the cohomology of `d`. -/
structure IsCocycleBasis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (d : Module.End K V) (z : ι → V) : Prop where
  map_eq_zero : ∀ i, d (z i) = 0
  exists_eq : ∀ v, d v = 0 → ∃ (c : ι → K) (u : V), v = ∑ i, c i • z i + d u
  eq_zero : ∀ (c : ι → K) (u : V), ∑ i, c i • z i = d u → c = 0

section States

variable {K : Type*} [Field K] {P : Diagram.PD} (o : P.Orientation) {I I' : P.State → Type*}
  [Finite (Σ s, I s)] [Finite (Σ s, I' s)]

/-- The map that sends the enhanced states to the functions `z`. -/
def ofStates (z : ∀ s, (P.Circle s → Bool) → I s →₀ K) :
    (EnhancedState P → K) →ₗ[K] ((Σ s, I s) → K) :=
  LinearMap.pi fun y => ∑ ℓ : P.Circle y.1 → Bool, z y.1 ℓ y.2 • LinearMap.proj ⟨y.1, ℓ⟩

theorem part_ofStates (z : ∀ s, (P.Circle s → Bool) → I s →₀ K) (c : EnhancedState P → K)
    (s : P.State) : part s (ofStates z c) = ∑ ℓ, c ⟨s, ℓ⟩ • z s ℓ := by
  ext x
  simp [part_apply, ofStates, Finsupp.finsetSum_apply, mul_comm]

theorem ofStates_single [DecidableEq (EnhancedState P)]
    (z : ∀ s, (P.Circle s → Bool) → I s →₀ K) (s : P.State) (ℓ : P.Circle s → Bool) :
    ofStates z (Pi.single ⟨s, ℓ⟩ 1) = ofPart s (z s ℓ) := ext_part fun s' => by
  rw [part_ofStates]
  by_cases h : s = s'
  · subst h
    rw [part_ofPart, Finset.sum_eq_single ℓ (fun ℓ' _ h => ?_) (by simp), Pi.single_eq_same,
      one_smul]
    rw [Pi.single_eq_of_ne (fun h' => h (by simpa using h')), zero_smul]
  · rw [part_ofPart_of_ne h]
    exact Finset.sum_eq_zero fun ℓ' _ => by
      rw [Pi.single_eq_of_ne fun h' => h (congrArg EnhancedState.state h').symm, zero_smul]

variable {o}

theorem isCohomologyBasis_ofStates {d₀ : ∀ s, Module.End K (I s →₀ K)}
    {z : ∀ s, (P.Circle s → Bool) → I s →₀ K} (hz : ∀ s, IsCocycleBasis (d₀ s) (z s))
    {σ : (Σ s, I s) → ℤ} (hσ : ∀ s ℓ x, z s ℓ x ≠ 0 → σ ⟨s, x⟩ = (stateGrade o ⟨s, ℓ⟩).2) :
    IsCohomologyBasis (fun x => (x.1, σ x)) (stateGrade o) (sumMap d₀) (ofStates z) := by
  refine ⟨fun x y hxy => ?_, fun c => ext_part fun s => ?_, fun v hv => ?_, fun c u hcu => ?_⟩
  · obtain ⟨s, y⟩ := y
    rw [← part_apply (ofStates z _) s y, part_ofStates, Finsupp.finsetSum_apply] at hxy
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    rw [Finsupp.smul_apply, smul_eq_mul] at hℓ
    obtain rfl : x = ⟨s, ℓ⟩ := by_contra fun h =>
      left_ne_zero_of_mul hℓ (Pi.single_eq_of_ne (Ne.symm h) _)
    exact Prod.ext rfl (hσ s ℓ y (right_ne_zero_of_mul hℓ)).symm
  · rw [part_sumMap, part_ofStates, map_sum, map_zero]
    exact Finset.sum_eq_zero fun ℓ _ => by rw [map_smul, (hz s).map_eq_zero, smul_zero]
  · choose c u hcu using fun s => (hz s).exists_eq (part s v) (by rw [← part_sumMap, hv, map_zero])
    refine ⟨fun x => c x.state x.label, fun x => u x.1 x.2, ext_part fun s => ?_⟩
    rw [map_add, part_ofStates, part_sumMap, hcu,
      show part s (fun x => u x.1 x.2) = u s from Finsupp.ext fun x => rfl]
  · funext ⟨s, ℓ⟩
    refine congrFun ((hz s).eq_zero (fun ℓ => c ⟨s, ℓ⟩) (part s u) ?_) ℓ
    rw [← part_ofStates, hcu, part_sumMap]

variable {G G' : Type*} {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'} {deg : G → ℤ} {deg' : G' → ℤ}
  {n : ℤ} {d : Module.End K (G →₀ K)} {d' : Module.End K (G' →₀ K)} {φ b : (G →₀ K) →ₗ[K] (G' →₀ K)}
  {X : P.Edge → Module.End K (G →₀ K)} {d₀ : ∀ s, Module.End K (I s →₀ K)}
  {d₀' : ∀ s, Module.End K (I' s →₀ K)} {φ₀ b₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)}
  {X₀ : P.Edge → ∀ s, Module.End K (I s →₀ K)} {X₀' : P.Edge → ∀ s, Module.End K (I' s →₀ K)}
  {w : K} {z : ∀ s, (P.Circle s → Bool) → I s →₀ K}

/-- **Complexes with parts for the states of a diagram have Khovanov homology** if every part has a
basis of labellings. -/
theorem nonempty_gradedCohomology_equiv_of_states [CharZero K]
    (hd : IsTriangular e e deg deg 1 d d₀) (hdd : ∀ v, d (d v) = 0)
    (hd' : IsTriangular e' e' deg' deg' 1 d' d₀') (hdd' : ∀ v, d' (d' v) = 0)
    (hz : ∀ s, IsCocycleBasis (d₀ s) (z s))
    (hdeg : ∀ s ℓ x, z s ℓ x ≠ 0 → deg (e ⟨s, x⟩) = (stateGrade o ⟨s, ℓ⟩).2 + n)
    (hφ : IsTriangular e e' deg deg' 0 φ φ₀) (hφd : ∀ v, φ (d v) = d' (φ v))
    (hφz : ∀ s, IsCocycleBasis (d₀' s) fun ℓ => φ₀ s (z s ℓ))
    (hb : IsTriangular e e' deg deg' 0 b b₀) (hbd : ∀ v, b (d v) = d' (b v))
    (hX : ∀ a, IsTriangular e e deg deg 2 (X a) (X₀ a)) (hXd : ∀ a v, X a (d v) = d (X a v))
    (hX' : ∀ a s v, X₀' a s (d₀' s v) = d₀' s (X₀' a s v))
    (hmark : ∀ a s ℓ, ∃ u, X₀ a s (z s ℓ) =
      (if ℓ (P.circleOf s a) = false then z s (update ℓ (P.circleOf s a) true) else 0) + d₀ s u)
    (hφX : ∀ a s ℓ, ∃ u, φ₀ s (X₀ a s (z s ℓ)) - X₀' a s (φ₀ s (z s ℓ)) = d₀' s u)
    (hw : w ≠ 0) (hbX : ∀ a s ℓ, ∃ u, b₀ s (X₀ a s (z s ℓ)) - X₀' a s (b₀ s (z s ℓ)) =
      w • φ₀ s (X₀ a s (z s ℓ)) + d₀' s u)
    (hne : ∀ s k, s k = false → ∃ ℓ, ∀ u, ∃ y,
      d ((z s ℓ).mapDomain fun x => e ⟨s, x⟩) (e ⟨update s k true, y⟩) ≠ d₀ _ u y) (k : ℤ) :
    Nonempty (gradedCohomology d (fun i => Finsupp.supported K K {x | deg x = i}) (k + n) ≃ₗ[K]
      ⨁ i : ℤ, homology K P o i (i - k)) := by
  classical
  let C (k : ℤ) : Submodule K ((Σ s, I s) → K) :=
    (Finsupp.supported K K {x | deg x = k + n}).map (partValues e).toLinearMap
  have hC : ∀ k f, f ∈ C k ↔ ∀ x, f x ≠ 0 → deg (e x) - n = k := fun k f => by
    obtain ⟨v, rfl⟩ := (partValues e).surjective f
    have h1 : partValues e v ∈ C k ↔ v ∈ Finsupp.supported K K {x | deg x = k + n} :=
      ⟨fun ⟨w, hw, h⟩ => (partValues e).injective h ▸ hw, fun h => ⟨v, h, rfl⟩⟩
    rw [h1, Finsupp.mem_supported', ← e.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [partValues_apply, Set.mem_ofPred, ← sub_eq_iff_eq_add, not_imp_comm]
  have e1 : d ∘ₗ d = 0 := LinearMap.ext hdd
  have e2 : d' ∘ₗ d' = 0 := LinearMap.ext hdd'
  have e3 : φ ∘ₗ d = d' ∘ₗ φ := LinearMap.ext hφd
  have e4 : b ∘ₗ d = d' ∘ₗ b := LinearMap.ext hbd
  have e5 : ∀ a, X a ∘ₗ d = d ∘ₗ X a := fun a => LinearMap.ext (hXd a)
  have h0 : ofStates (fun s ℓ => φ₀ s (z s ℓ)) = sumMap φ₀ ∘ₗ ofStates z :=
    LinearMap.ext fun c => ext_part fun s => by
      rw [part_ofStates, LinearMap.comp_apply, part_sumMap, part_ofStates, map_sum]
      simp only [map_smul]
  have hφ' := isCohomologyBasis_ofStates (o := o) (σ := fun x => deg' (e' x) - n) hφz
    fun s ℓ y h => by
      obtain ⟨x, hx, hxy⟩ := (hφ.isBlockMap n).diagonal.exists_ne_zero (v := ofPart s (z s ℓ))
        (y := ⟨s, y⟩) (by rwa [sumMap_apply, part_ofPart])
      obtain ⟨s', x⟩ := x
      obtain rfl : s' = s := hxy.1
      rw [← part_apply (ofPart s' _), part_ofPart] at hx
      have h1 := hxy.2
      rw [hdeg _ _ _ hx] at h1
      simpa using h1
  rw [h0] at hφ'
  obtain ⟨f⟩ := nonempty_gradedCohomology_equiv_of_blocks (o := o) (C := C) (hd.isBlockMap n)
    (fun v => by rw [onParts_comp, e1, onParts_zero]) (hd'.isBlockMap n)
    (fun v => by rw [onParts_comp, e2, onParts_zero])
    (isCohomologyBasis_ofStates hz fun s ℓ x h => by rw [hdeg s ℓ x h, add_sub_cancel_right])
    (hφ.isBlockMap n) (fun v => by rw [onParts_comp, e3, onParts_comp]) hφ'
    (hb.isBlockMap n) (fun v => by rw [onParts_comp, e4, onParts_comp])
    (fun a => (hX a).isBlockMap n)
    (fun a v => by rw [onParts_comp, e5, onParts_comp])
    (X₀' := fun a => sumMap (X₀' a)) (fun a v => ext_part fun s => by simp only [part_sumMap, hX'])
    (fun a s ℓ => by
      obtain ⟨u, hu⟩ := hmark a s ℓ
      refine ⟨ofPart s u, ?_⟩
      rw [ofStates_single, ofStates_single, sumMap_ofPart, sumMap_ofPart, hu, map_add]
      congr 1
      split_ifs
      · rfl
      · rw [map_zero])
    (fun a x => by
      obtain ⟨s, ℓ⟩ := x
      obtain ⟨u, hu⟩ := hφX a s ℓ
      refine ⟨ofPart s u, ?_⟩
      simp only [ofStates_single, sumMap_ofPart, ← map_sub, hu])
    hw
    (fun a x => by
      obtain ⟨s, ℓ⟩ := x
      obtain ⟨u, hu⟩ := hbX a s ℓ
      refine ⟨ofPart s u, ?_⟩
      simp only [ofStates_single, sumMap_ofPart, ← map_sub, hu, map_add, map_smul])
    (fun s k hk => by
      obtain ⟨ℓ, hℓ⟩ := hne s k hk
      refine ⟨ℓ, fun u => ?_⟩
      obtain ⟨y, hy⟩ := hℓ (part _ u)
      refine ⟨⟨_, y⟩, rfl, ?_⟩
      rw [ofStates_single, sumMap_apply]
      change partValues e (d ((partValues e).symm _)) _ ≠ _
      rwa [partValues_symm_ofPart, partValues_apply])
    hC k
  obtain ⟨f'⟩ := SeidelSmith.nonempty_gradedCohomology_shift (D := d) (c := n)
    (C := fun i => Finsupp.supported K K {x | deg x = i}) (fun _ => rfl) k
  obtain ⟨f''⟩ := SeidelSmith.nonempty_gradedCohomology_equiv (D := d) (D' := onParts e e d)
    (C := fun i => Finsupp.supported K K {x | deg x = i + n}) (C' := C) (partValues e)
    (fun v => by simp [onParts]) (fun k v => by
      refine ⟨fun ⟨w, hw, h⟩ => (partValues e).injective h ▸ hw, fun h => ⟨v, h, rfl⟩⟩) k
  exact ⟨f'.trans (f''.trans f)⟩

end States

end SymplecticKhovanov
