/-
The moves as permutations, and the separation of their orbits.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Layers
import Canon.Lemmas.LinkHomotopy.Decide.OrbitSeparation

/-!
# The moves and their orbits

Conjugations and partial conjugations generate a group of permutations of the classes over points
of a circle.  It respects the layers and every normal subgroup that all endomorphisms keep, so its
orbits are separated in finite quotients.

## Main definitions and results

* `LinkHomotopy.radialRetract`, `LinkHomotopy.partialConj`, `LinkHomotopy.moveGroup`.
* `LinkHomotopy.exists_separating_congruence`.
-/

open Set Function
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- The retraction along the radial arc. -/
def radialRetract (hp : OnCircle p) (i : Fin (n + 1)) : ConfigClass p →* ConfigClass p :=
  retract (hp.isEscapeArc_radialArc i)

variable (hp : OnCircle p)

/-- A partial conjugation by an element of the kernel of a deletion. -/
def partialConj (i : Fin (n + 1)) (y : ConfigClass p) (hy : radialRetract hp i y = 1) :
    Equiv.Perm (ConfigClass p) where
  toFun x := y * (x * (radialRetract hp i x)⁻¹) * y⁻¹ * radialRetract hp i x
  invFun x := y⁻¹ * (x * (radialRetract hp i x)⁻¹) * y * radialRetract hp i x
  left_inv x := by
    have h := retract_retract (hp.isEscapeArc_radialArc i) x
    simp only [radialRetract] at hy ⊢
    simp only [_root_.map_mul, _root_.map_inv, hy, h]
    group
  right_inv x := by
    have h := retract_retract (hp.isEscapeArc_radialArc i) x
    simp only [radialRetract] at hy ⊢
    simp only [_root_.map_mul, _root_.map_inv, hy, h]
    group

/-- The value of a partial conjugation. -/
theorem partialConj_apply (i : Fin (n + 1)) (y : ConfigClass p) (hy : radialRetract hp i y = 1)
    (x : ConfigClass p) : partialConj hp i y hy x =
      y * (x * (radialRetract hp i x)⁻¹) * y⁻¹ * radialRetract hp i x :=
  rfl

/-- The generators of the group of moves. -/
def moveSet : Set (Equiv.Perm (ConfigClass p)) :=
  {π | (∃ g, ∀ x, π x = g * x * g⁻¹) ∨ ∃ i y hy, π = partialConj hp i y hy}

/-- The group of moves. -/
def moveGroup : Subgroup (Equiv.Perm (ConfigClass p)) :=
  Subgroup.closure (moveSet hp)

/-- The inverse of a generator is a generator. -/
theorem inv_mem_moveSet {π : Equiv.Perm (ConfigClass p)} (h : π ∈ moveSet hp) :
    π⁻¹ ∈ moveSet hp := by
  rcases h with ⟨g, hg⟩ | ⟨i, y, hy, rfl⟩
  · refine Or.inl ⟨g⁻¹, fun x => π.injective ?_⟩
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hg]
    group
  · refine Or.inr ⟨i, y⁻¹, by rw [_root_.map_inv, hy, inv_one],
      Equiv.ext fun x => (partialConj hp i y hy).injective ?_⟩
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, partialConj_apply, partialConj_apply]
    have h := retract_retract (hp.isEscapeArc_radialArc i) x
    simp only [radialRetract] at hy ⊢
    simp only [_root_.map_mul, _root_.map_inv, hy, h]
    group

/-- A move keeps the cosets of a normal subgroup that the retractions keep. -/
theorem map_coset_of_mem_moveGroup {M : Subgroup (ConfigClass p)} [M.Normal]
    (hM : ∀ i z, z ∈ M → radialRetract hp i z ∈ M) {π : Equiv.Perm (ConfigClass p)}
    (hπ : π ∈ moveGroup hp) {x y : ConfigClass p} (hxy : x⁻¹ * y ∈ M) : (π x)⁻¹ * π y ∈ M := by
  suffices h : ∀ π ∈ moveSet hp, ∀ x y : ConfigClass p,
      x⁻¹ * y ∈ M → (π x)⁻¹ * π y ∈ M by
    induction hπ using Subgroup.closure_induction'' generalizing x y with
    | mem π hπ => exact h π hπ x y hxy
    | inv_mem π hπ => exact h _ (inv_mem_moveSet hp hπ) x y hxy
    | one => exact hxy
    | mul π σ _ _ h1 h2 => exact h1 (h2 hxy)
  intro π hπ x y hxy
  rw [← QuotientGroup.eq] at hxy ⊢
  rcases hπ with ⟨g, hg⟩ | ⟨i, z, hz, rfl⟩
  · rw [hg, hg]
    simp [hxy]
  · have he : ((radialRetract hp i x : ConfigClass p) : ConfigClass p ⧸ M) =
        (radialRetract hp i y : ConfigClass p) := by
      rw [QuotientGroup.eq, ← _root_.map_inv, ← _root_.map_mul]
      exact hM i _ (QuotientGroup.eq.1 hxy)
    simp [partialConj_apply, hxy, he]

/-- A move commutes with translations by a layer, modulo the next one. -/
theorem translate_of_mem_moveGroup {m : ℕ} {π : Equiv.Perm (ConfigClass p)}
    (hπ : π ∈ moveGroup hp) {x z : ConfigClass p} (hz : z ∈ filt p m) :
    (π x * z)⁻¹ * π (x * z) ∈ filt p (m + 1) := by
  suffices h : ∀ π ∈ moveSet hp, ∀ x : ConfigClass p,
      (π x * z)⁻¹ * π (x * z) ∈ filt p (m + 1) by
    induction hπ using Subgroup.closure_induction'' generalizing x with
    | mem π hπ => exact h π hπ x
    | inv_mem π hπ => exact h _ (inv_mem_moveSet hp hπ) x
    | one => simp [one_mem]
    | mul π σ hπ hσ h1 h2 =>
      have h3 := map_coset_of_mem_moveGroup hp
        (fun i _ h => retract_mem_filt (hp.isEscapeArc_radialArc i) h)
        hπ (h2 (x := x))
      simpa [mul_assoc] using mul_mem (h1 (x := σ x)) h3
  intro π hπ x
  have hc : ∀ z' ∈ filt p m, ∀ g : ConfigClass p, (g : ConfigClass p ⧸ filt p (m + 1)) * z' =
      z' * g := fun z' hz' g => by
    have := (QuotientGroup.eq_one_iff _).2 (commute_layer hp g hz')
    rwa [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  rw [← QuotientGroup.eq, QuotientGroup.mk_mul]
  rcases hπ with ⟨g, hg⟩ | ⟨i, y, hy, rfl⟩
  · simp only [hg, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_assoc _ _ (z : ConfigClass p ⧸ filt p (m + 1)), ← QuotientGroup.mk_inv, hc z hz g⁻¹]
    group
  · have hez := retract_mem_filt (hp.isEscapeArc_radialArc i) hz
    simp only [partialConj_apply, radialRetract, _root_.map_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, mul_inv_rev]
    set e := retract (hp.isEscapeArc_radialArc i)
    generalize hE : ((e z : ConfigClass p) : ConfigClass p ⧸ filt p (m + 1)) = E
    generalize hX : ((e x : ConfigClass p) : ConfigClass p ⧸ filt p (m + 1)) = X
    have hEc : ∀ g : ConfigClass p ⧸ filt p (m + 1), g * E = E * g := fun g => by
      induction g using QuotientGroup.induction_on with | H g => exact hE ▸ hc _ hez g
    have hzc : ∀ g : ConfigClass p ⧸ filt p (m + 1), g * (z : _ ⧸ filt p (m + 1)) = z * g :=
      fun g => by induction g using QuotientGroup.induction_on with | H g => exact hc _ hz g
    set W := X⁻¹ * ((y : ConfigClass p ⧸ filt p (m + 1))⁻¹ * X) with hW
    have hcancel : E⁻¹ * (W * E) = W := by rw [hEc, inv_mul_cancel_left]
    have hzW : W * (z : ConfigClass p ⧸ filt p (m + 1)) = z * W := hzc W
    simp only [hW, mul_assoc] at hcancel hzW ⊢
    rw [hcancel, hzW]

/-- The layered action of the group of moves. -/
def moveAction : LayeredAction (ConfigClass p) where
  perms := moveGroup hp
  Good M := M.Normal ∧ M.FiniteIndex ∧ ∀ ψ : ConfigClass p →* ConfigClass p, M ≤ M.comap ψ
  good_top := ⟨inferInstance, inferInstance, fun ψ => le_top.trans (Subgroup.comap_top ψ).ge⟩
  good_inf := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
    ⟨inferInstance, inferInstance, fun ψ _ hx => ⟨h3 ψ hx.1, h3' ψ hx.2⟩⟩
  good_normal h := h.1
  good_finiteIndex h := h.2.1
  length := n + 1
  filt := filt p
  filt_zero := filt_zero p
  filt_length := filt_self p
  filt_normal m := filt_normal p m
  filt_le := filt_succ_le p
  index m := Σ _ : Fin (m + 1) ↪ Fin (n + 1), CoordIndex (Fin m)
  finite_index m := by
    have : Finite (CoordIndex (Fin m)) :=
      ((FreeGroup.nodupWords (Fin m)).finite_toSet.subset fun _ h =>
        FreeGroup.mem_nodupWords.2 h.1).to_subtype
    infer_instance
  coord m := (exists_layerCoord hp m).choose
  coord_eq_one_iff m := (exists_layerCoord hp m).choose_spec.1
  residual m t ht := by
    obtain ⟨M, hn, hf, hM⟩ := (exists_layerCoord hp m).choose_spec.2 t ht
    have hfin : (gens p).Finite := (Set.finite_range fun q : Fin (n + 1) × Fin (n + 1) =>
      gen p q.1 q.2).subset fun x ⟨j, k, _, hx⟩ => ⟨(j, k), hx⟩
    obtain ⟨M', hle, hn', hf', hs⟩ := exists_endoStable_le hfin (closure_gens_eq_top hp) M
    exact ⟨M', ⟨hn', hf', hs⟩, fun z hz => hM z (hle hz)⟩
  map_good π hπ {M} hM x y hxy := by
    have := hM.1
    exact map_coset_of_mem_moveGroup hp (fun i _ h => hM.2.2 (radialRetract hp i) h) hπ hxy
  map_filt π hπ m x y hxy :=
    map_coset_of_mem_moveGroup hp (fun i _ h => retract_mem_filt _ h) hπ hxy
  map_translate π hπ m x z hz := translate_of_mem_moveGroup hp hπ hz

/-- **Separation.**  A class outside the orbit of another stays outside modulo a normal subgroup
of finite index that all endomorphisms keep. -/
theorem exists_separating_congruence {x x' : ConfigClass p}
    (h : ∀ π ∈ moveGroup hp, π x ≠ x') :
    ∃ M : Subgroup (ConfigClass p), M.Normal ∧ M.FiniteIndex ∧
      (∀ ψ : ConfigClass p →* ConfigClass p, M ≤ M.comap ψ) ∧
      ∀ π ∈ moveGroup hp, x'⁻¹ * π x ∉ M := by
  obtain ⟨M, ⟨h1, h2, h3⟩, h4⟩ := (moveAction hp).exists_separating x h
  exact ⟨M, h1, h2, h3, h4⟩

end LinkHomotopy

end
