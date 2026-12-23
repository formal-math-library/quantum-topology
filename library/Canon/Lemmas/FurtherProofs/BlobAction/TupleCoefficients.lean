import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries
import Canon.Lemmas.FurtherProofs.BlobAction.ProjectiveCoefficients
import Mathlib.Algebra.DirectSum.Finsupp

/-!
# Signed tuples with labels in varying submodules

Let `W p S` be submodules of the labels `V S`, increasing in the element `p` of a preorder `P` and
preserved if elements of `S` are forgotten.  The tuples with labels in `W p` form a functor on `P`
with values in complexes.  If the labels in `W p` decompose naturally into labels in `W q` with `q`
in a subset of `P`, then so do the tuples.

## Main definitions

* `FurtherProofs.BlobAction.tupleCoefficients`: the functor.
* `FurtherProofs.BlobAction.tupleSection`: natural decompositions of the tuples.
-/

open CategoryTheory Opposite DirectSum PLBlob.SignedTuples

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

variable {k : Type w} [CommRing k] {β P : Type v} [Preorder P] {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k}
  {W : P → ∀ Q : Finset β, Submodule k (V.obj (op Q))}

/-- The tuples with labels in submodules that depend on an element of a preorder. -/
def tupleCoefficients (hW : ∀ {p q}, p ≤ q → ∀ Q, W p Q ≤ W q Q)
    (hres : ∀ p {Q R} (h : R ⊆ Q), ∀ x ∈ W p Q, res V h x ∈ W p R) :
    Coefficients.{w, v, u} k P where
  X n p := ModuleCat.of k (chainsIn (W p) n)
  res n _ _ h := Submodule.inclusion (chainsIn_mono (hW h) n)
  d n p := (boundary V n).restrict fun _ hy => boundary_mem_chainsIn (hres p) hy
  res_self _ _ _ _ := rfl
  res_res n _ _ _ h h' x := Subtype.ext <| by
    rw [Submodule.coe_inclusion, Submodule.coe_inclusion, Submodule.coe_inclusion]
  d_res n _ _ h x := Subtype.ext <| by
    rw [Submodule.coe_inclusion, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply,
      Submodule.coe_inclusion]
  d_d n _ x := Subtype.ext (LinearMap.congr_fun (boundary_comp V n) x.1)

section Decomposition

variable {S : Type*} (τ : ∀ Q : Finset β, V.obj (op Q) →ₗ[k] S →₀ V.obj (op Q))

theorem decomposition_res {Q R : Finset β} (e : R = Q) (x : V.obj (op Q)) (q : S) :
    τ R (res V e.le x) q = res V e.le (τ Q x q) := by
  subst e
  rw [res_refl, res_refl]

/-- A decomposition of the labels decomposes the tuples. -/
def decompose (m : ℕ) : Chains V m →ₗ[k] S →₀ Chains V m :=
  lift (fun B => Finsupp.mapRange.linearMap (gen V B le_rfl) ∘ₗ τ (entries B)) fun B σ x =>
    Finsupp.ext fun q => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_apply, decomposition_res τ (entries_reorder B σ), gen_res,
        gen_reorder V B σ le_rfl]
      rfl

theorem decompose_gen {m : ℕ} (B : Fin m ↪ β) (x : V.obj (op (entries B))) :
    decompose τ m (gen V B le_rfl x) =
      Finsupp.mapRange.linearMap (gen V B le_rfl) (τ (entries B) x) := by
  rw [decompose, lift_gen, res_refl]
  rfl

variable {τ} {W' : ∀ Q : Finset β, Submodule k (V.obj (op Q))} {m : ℕ} {y : Chains V m}

theorem decompose_mem {W'' : ∀ Q : Finset β, Submodule k (V.obj (op Q))} {q : S}
    (h : ∀ Q, ∀ x ∈ W' Q, τ Q x q ∈ W'' Q) (hy : y ∈ chainsIn W' m) :
    decompose τ m y q ∈ chainsIn W'' m := by
  refine chainsIn_le (N := (chainsIn W'' m).comap (Finsupp.lapply q ∘ₗ decompose τ m))
    (fun B x hx => ?_) hy
  rw [Submodule.mem_comap, LinearMap.comp_apply, decompose_gen]
  exact gen_mem_chainsIn le_rfl ((res_refl V _ _).symm ▸ h _ x hx)

theorem decompose_eq_zero {q : S} (h : ∀ Q, ∀ x ∈ W' Q, τ Q x q = 0) (hy : y ∈ chainsIn W' m) :
    decompose τ m y q = 0 := by
  refine chainsIn_le (N := LinearMap.ker (Finsupp.lapply q ∘ₗ decompose τ m)) (fun B x hx => ?_) hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply, decompose_gen]
  exact (congrArg (gen V B le_rfl) (h _ x hx)).trans (map_zero _)

theorem sum_decompose (h : ∀ Q, ∀ x ∈ W' Q, (τ Q x).sum (fun _ y => y) = x)
    (hy : y ∈ chainsIn W' m) : (decompose τ m y).sum (fun _ y => y) = y := by
  refine chainsIn_le (N := LinearMap.eqLocus (Finsupp.lsum k (fun _ : S => .id) ∘ₗ decompose τ m)
    .id) (fun B x hx => ?_) hy
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, decompose_gen, Finsupp.lsum_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.sum_mapRange_index fun _ => map_zero _]
  exact (map_finsuppSum (gen V B le_rfl) _ _).symm.trans (congrArg _ (h _ x hx))

end Decomposition

/-- A linear map to families of elements of submodules. -/
theorem exists_codRestrict {S A M : Type*} [AddCommGroup A] [Module k A] [AddCommGroup M]
    [Module k M] (f : A →ₗ[k] S →₀ M) {N : S → Submodule k M} (h : ∀ a q, f a q ∈ N q) :
    ∃ g : A →ₗ[k] ⨁ q, N q, ∀ a q, (g a q : M) = f a q := by
  classical
  let j : (⨁ q, N q) →ₗ[k] ⨁ _ : S, M := DirectSum.lmap fun q => (N q).subtype
  have hj : Function.Injective j :=
    (DirectSum.lmap_injective _).2 fun q => Subtype.val_injective
  let f' : A →ₗ[k] LinearMap.range j :=
    ((finsuppLEquivDirectSum k M S).toLinearMap ∘ₗ f).codRestrict _ fun a => by
      rw [DirectSum.range_lmap]
      exact fun q _ => ⟨⟨f a q, h a q⟩, (finsuppLEquivDirectSum_apply k M S (f a) q).symm⟩
  refine ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ f', fun a q => ?_⟩
  have := congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply (f' a))
  exact (DFunLike.congr_fun this q).trans (finsuppLEquivDirectSum_apply k M S (f a) q)

section

variable (hW : ∀ {p q}, p ≤ q → ∀ Q, W p Q ≤ W q Q)
  (hres : ∀ p {Q R} (h : R ⊆ Q), ∀ x ∈ W p Q, res V h x ∈ W p R)

/-- The inclusion of the tuples with labels in given submodules. -/
def tupleIncl (n : ℕ) (p : P) : (tupleCoefficients hW hres).X n p →ₗ[k] Chains V n :=
  (chainsIn (W p) n).subtype

theorem tupleIncl_injective (n : ℕ) (p : P) : Function.Injective (tupleIncl hW hres n p) :=
  Subtype.val_injective

theorem tupleIncl_mem {n : ℕ} {p : P} (x : (tupleCoefficients hW hres).X n p) :
    tupleIncl hW hres n p x ∈ chainsIn (W p) n :=
  x.2

theorem tupleIncl_res (n : ℕ) {p q : P} (h : p ≤ q) (x : (tupleCoefficients hW hres).X n p) :
    tupleIncl hW hres n q ((tupleCoefficients hW hres).res n h x) = tupleIncl hW hres n p x :=
  Submodule.coe_inclusion (chainsIn_mono (hW h) n) x

theorem tupleIncl_d (n : ℕ) (p : P) (x : (tupleCoefficients hW hres).X (n + 1) p) :
    tupleIncl hW hres n p ((tupleCoefficients hW hres).d n p x) =
      boundary V n (tupleIncl hW hres (n + 1) p x) :=
  rfl

variable {S : Set P} {τ : ∀ Q : Finset β, V.obj (op Q) →ₗ[k] S →₀ V.obj (op Q)}

theorem exists_components (hτ : ∀ p Q, ∀ x ∈ W p Q, ∀ q : S, τ Q x q ∈ W q Q) (n : ℕ) (p : P) :
    ∃ g : (tupleCoefficients hW hres).X n p →ₗ[k] ⨁ q : S, (tupleCoefficients hW hres).X n q,
      ∀ x (q : S), tupleIncl hW hres n q (g x q) = decompose τ n (tupleIncl hW hres n p x) q :=
  exists_codRestrict (decompose τ n ∘ₗ (chainsIn (W p) n).subtype)
    (N := fun q : S => chainsIn (W q) n) fun y q =>
      decompose_mem (fun Q x hx => hτ p Q x hx q) y.2

/-- Natural decompositions of the labels give natural decompositions of the tuples. -/
def tupleSection (hτ : ∀ p Q, ∀ x ∈ W p Q, ∀ q : S, τ Q x q ∈ W q Q)
    (hle : ∀ p Q, ∀ x ∈ W p Q, ∀ q : S, τ Q x q ≠ 0 → (q : P) ≤ p)
    (hsum : ∀ p Q, ∀ x ∈ W p Q, (τ Q x).sum (fun _ y => y) = x) :
    (tupleCoefficients hW hres).Section S :=
  let F := tupleCoefficients hW hres
  have h := exists_components hW hres hτ
  have hle' (n : ℕ) (p : P) (x : F.X n p) (q : S) (hq : (h n p).choose x q ≠ 0) : (q : P) ≤ p := by
    by_contra hqp
    refine hq (tupleIncl_injective hW hres n q (((h n p).choose_spec x q).trans ?_))
    rw [map_zero]
    exact decompose_eq_zero (fun Q y hy => by_contra fun h' => hqp (hle p Q y hy q h'))
      (tupleIncl_mem hW hres x)
  { toFun := fun n p => (h n p).choose
    res_apply := fun n p q hpq x => DFinsupp.ext fun r => tupleIncl_injective hW hres n r <| by
      rw [(h n q).choose_spec, (h n p).choose_spec, tupleIncl_res]
    le_of_ne_zero := hle'
    sum_apply := fun n p x => by
      classical
      have hyx := (h n p).choose_spec x
      set y : ⨁ q : S, F.X n q := (h n p).choose x
      refine tupleIncl_injective hW hres n p
        (Eq.trans ?_ (sum_decompose (hsum p) (tupleIncl_mem hW hres x)))
      rw [Finsupp.sum_of_support_subset _ (s := DFinsupp.support y) (fun q hq => ?_) _
        fun _ _ => rfl]
      · conv_lhs => rw [← DirectSum.sum_support_of y]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp := hle' n p x q (DFinsupp.mem_support_iff.1 hq)
        exact (congrArg (tupleIncl hW hres n p) (Coefficients.gather_lof _ q hqp (y q))).trans
          ((tupleIncl_res hW hres n hqp (y q)).trans (hyx q))
      · exact DFinsupp.mem_support_iff.2 fun h' => Finsupp.mem_support_iff.1 hq
          ((hyx q).symm.trans (h' ▸ map_zero _)) }

end

end FurtherProofs.BlobAction
