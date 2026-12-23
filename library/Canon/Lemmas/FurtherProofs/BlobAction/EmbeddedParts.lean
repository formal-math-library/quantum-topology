/-
Resolutions of functors on part of a preorder.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomotopyColimit
import Canon.Lemmas.FurtherProofs.BlobAction.Labels

/-!
# Resolutions of functors on part of a preorder

## Main results

* `FurtherProofs.BlobAction.contractsBelow_congr`: the resolution at an element depends on the
  smaller elements only.
* `FurtherProofs.BlobAction.contractsBelow_image`: if a functor on part of a preorder is the
  homotopy colimit of its values at small elements, then so is each extension of the functor.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

open Set

variable {k : Type u} [CommRing k] {P Q : Type v} [Preorder P] [Preorder Q]

/-- A complex that is deformed to a contractible one is contractible. -/
theorem contractsBelow_of_retract {F : Coefficients.{u, v, w} k Q} {G : Coefficients.{u, v, w} k P}
    {q : Q} {p : P} (r : ∀ n, F.X n q →ₗ[k] G.X n p) (j : ∀ n, G.X n p →ₗ[k] F.X n q)
    (K : ∀ n, F.X n q →ₗ[k] F.X (n + 1) q) (hr : ∀ n y, G.d n p (r (n + 1) y) = r n (F.d n q y))
    (hj : ∀ n y, F.d n q (j (n + 1) y) = j n (G.d n p y))
    (K0 : ∀ y, F.d 0 q (K 0 y) = y - j 0 (r 0 y))
    (K1 : ∀ n y, F.d (n + 1) q (K (n + 1) y) + K n (F.d n q y) = y - j (n + 1) (r (n + 1) y))
    (h : ContractsBelow G p ⊤) : ContractsBelow F q ⊤ := by
  obtain ⟨h, h0, h1⟩ := h
  refine ⟨fun n => K n + j (n + 1) ∘ₗ h n ∘ₗ r n, fun _ y => ?_, fun n _ y => ?_⟩
  · rw [LinearMap.add_apply, map_add, K0, LinearMap.comp_apply, hj, LinearMap.comp_apply,
      h0 (by simp), sub_add_cancel]
  · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply, hj,
      add_add_add_comm, K1, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_add, ← hr, h1 n (by simp), sub_add_cancel]

/-- The resolution at an element depends on the smaller elements only. -/
theorem contractsBelow_congr {F : Coefficients.{u, v, w} k P} {S T : Set P} {v : P}
    (h : ∀ q ≤ v, q ∈ S ↔ q ∈ T) (hS : ContractsBelow (F.resolution S) v ⊤) :
    ContractsBelow (F.resolution T) v ⊤ := by
  have hU (T : Set P) : ∀ ⦃p q : P⦄, p ∈ Iic v → q ∈ T → q ≤ p → q ∈ Iic v :=
    fun _ _ hp _ hq => hq.trans hp
  have key {S T : Set P} (h : ∀ q ≤ v, q ∈ S → q ∈ T) := exists_naturalMap (F := F) (S := S)
    (f := OrderHom.Subtype.val (· ∈ Iic v)) (G := F.resolution T) (m := ⊤) (hU S)
    (fun n p => F.coeff T n p) (fun n p q h x => F.resChains_coeff n h x)
    (fun n p x => F.dChains_coeff n x) fun q hq => contractsBelow_of_mem F (h q q.2 hq) _
  obtain ⟨r, hr⟩ := key fun q hq => (h q hq).2
  obtain ⟨j, hj⟩ := key fun q hq => (h q hq).1
  obtain ⟨K, -, K0, K1⟩ := exists_homotopy (F := F) (S := T)
    (f := OrderHom.Subtype.val (· ∈ Iic v)) (G := F.resolution T) (m := ⊤) (hU T)
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    ⟨fun n p => j.toFun n p ∘ₗ r.toFun n p, fun n p q h y =>
      (j.res_apply n p q h _).trans (congrArg _ (r.res_apply n p q h y)), fun n hn p y =>
        (j.d_apply n hn p _).trans (congrArg _ (r.d_apply n hn p y))⟩
    (fun n p x => ((congrArg _ (hr n p x)).trans (hj n p x)).symm)
    fun q hq => contractsBelow_of_mem F hq _
  let v' : Iic v := ⟨v, le_rfl⟩
  exact contractsBelow_of_retract (F := F.resolution T) (G := F.resolution S)
    (fun n => r.toFun n v') (fun n => j.toFun n v') (fun n => K n v')
    (fun n => r.d_apply n (ENat.natCast_lt_top n) v')
    (fun n => j.d_apply n (ENat.natCast_lt_top n) v') (K0 v')
    (fun n => K1 n (ENat.natCast_lt_top n) v') hS

variable (L : Coefficients.{u, v, w} k Q) (i : P →o Q)

/-- The values at the elements of part of a preorder. -/
def pullbackHom : CoefficientsHom (L.comp i) L i where
  app _ _ := LinearMap.id
  res_app _ _ _ _ _ := rfl
  d_app _ _ _ := rfl

variable {i}

theorem contractsBelow_image (hi : ∀ {p q}, i p ≤ i q → p ≤ q) (hinj : Function.Injective i)
    {S : Set P} {v : P} (h : ContractsBelow ((L.comp i).resolution S) v ⊤) :
    ContractsBelow (L.resolution (i '' S)) (i v) ⊤ := by
  let F := L.comp i
  let T : Set Q := i '' S
  have hU : ∀ ⦃p q : Q⦄, p ∈ range i → q ∈ T → q ≤ p → q ∈ range i :=
    fun _ _ _ hq _ => image_subset_range i S hq
  choose f₀ hf₀ using fun p : range i => p.2
  let f : range i →o P := ⟨f₀, fun p q h => hi (by rw [hf₀, hf₀]; exact h)⟩
  have hf (p : range i) : i (f p) = p := hf₀ p
  have hfv : f ⟨i v, mem_range_self v⟩ = v := hinj (hf _)
  -- the resolution is deformed to the one of the restriction
  obtain ⟨r, hr⟩ := exists_naturalMap (F := L) (S := T) (f := f) (G := F.resolution S) (m := ⊤) hU
    (fun n p => F.coeff S n (f p) ∘ₗ L.res n (hf p).ge)
    (fun n p q h x => (F.resChains_coeff n _ _).trans (congrArg (F.coeff S n (f q))
      ((L.res_res n _ _ x).trans (L.res_res n _ _ x).symm)))
    (fun n p x => (F.dChains_coeff n _).trans (congrArg (F.coeff S n (f p)) (L.d_res n _ x)))
    fun q ⟨s, hs, hsq⟩ => contractsBelow_of_mem F (hinj ((hf q).trans hsq.symm) ▸ hs) _
  have hST : ∀ p ∈ S, i p ∈ T := fun p hp => mem_image_of_mem i hp
  let j (n : ℕ) (p : range i) : F.chains S n (f p) →ₗ[k] L.chains T n p :=
    L.resChains T n (hf p).le ∘ₗ (pullbackHom L i).chains hST n (f p)
  have hj (n : ℕ) (p : range i) (y : F.chains S (n + 1) (f p)) :
      L.dChains T n p (j (n + 1) p y) = j n p (F.dChains S n (f p) y) :=
    (L.dChains_res n _ _).trans (congrArg _ ((pullbackHom L i).d_chains hST n (f p) y))
  obtain ⟨K, -, K0, K1⟩ := exists_homotopy (F := L) (S := T) (U := range i)
    (f := OrderHom.Subtype.val _) (G := L.resolution T) (m := ⊤) hU
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    ⟨fun n p => j n p ∘ₗ r.toFun n p, fun n p q h y => by
      refine Eq.trans ?_ (congrArg (j n q) (r.res_apply n p q h y))
      refine (L.resChains_res n _ _ _).trans (.trans ?_ (congrArg (L.resChains T n (hf q).le)
        ((pullbackHom L i).res_chains hST n (f.monotone h) _)))
      exact (L.resChains_res n _ _ _).symm, fun n hn p y =>
        (hj n p _).trans (congrArg (j n p) (r.d_apply n hn p y))⟩
    (fun n p x => by
      refine Eq.trans ?_ (congrArg (j n p) (hr n p x)).symm
      refine Eq.trans ?_ (congrArg (L.resChains T n (hf p).le)
        ((pullbackHom L i).chains_coeff hST n (f p) _)).symm
      exact ((congrArg (L.coeff T n p) ((L.res_res n _ _ x).trans (L.res_self n _ x))).symm.trans
        (L.resChains_coeff n (hf p).le _).symm))
    fun q hq => contractsBelow_of_mem L hq _
  let v' : range i := ⟨i v, mem_range_self v⟩
  exact contractsBelow_of_retract (F := L.resolution T) (G := F.resolution S) (q := i v) (p := f v')
    (fun n => r.toFun n v') (fun n => j n v') (fun n => K n v')
    (fun n => r.d_apply n (ENat.natCast_lt_top n) v') (fun n => hj n v') (K0 v')
    (fun n => K1 n (ENat.natCast_lt_top n) v') (hfv.symm ▸ h)

end FurtherProofs.BlobAction

end
