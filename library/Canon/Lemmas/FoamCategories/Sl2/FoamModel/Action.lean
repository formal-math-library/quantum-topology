/-
The action of placed foams on paths of colourings.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Model

/-!
# The action of placed foams

On paths a placed elementary foam acts as its operator between the labels of the two words around
it; whether the generator exists need not be asked, as the operator vanishes where it does not.

* `FoamCat.Sl2.Colouring.ActsAs`: a combination of foams acts on paths as a given operator.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {b : Option (Labels m)}
  {u v w : List (Rung m)}

/-- The labels above a chain are the image of those below. -/
theorem wordAct_labels {s : List (Colouring m)} {L R : Colouring m}
    (hs : IsChain rungMove u s) (hL : s.head? = some L) (hR : s.getLast? = some R) :
    wordAct Rung.act u (some (labels R)) = some (labels L) := by
  obtain ⟨c, t, rfl⟩ := hs.exists_cons
  obtain rfl : c = L := by simpa using hL
  exact hs.ok_head fits_step hR rfl

/-- An elementary foam that does not exist acts by zero. -/
theorem pieceOp_eq_zero {lo hi : List (Rung m)} (p : Piece m lo hi) {ℓ : Labels m}
    (hp : ¬ p.IsFoam ℓ) {s : List (Colouring m)}
    {R : Colouring m} (hs : IsChain rungMove p.dom s) (hR : s.getLast? = some R)
    (hℓ : ℓ = labels R) : pieceOp x p s = 0 := by
  by_contra hne
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 hne
  have hmem := Finsupp.mem_supported K _ |>.1 (pieceOp_mem (x := x) p hs) ht
  obtain ⟨hc, hh, hl⟩ := hmem
  obtain ⟨L, hL⟩ : ∃ L, s.head? = some L := by
    obtain ⟨c, t, rfl⟩ := hs.exists_cons
    exact ⟨c, rfl⟩
  have h₁ := wordAct_labels hs hL hR
  have h₂ := wordAct_labels hc (hh.trans hL) (hl.trans hR)
  refine hp (hℓ ▸ ⟨by rw [h₁]; rfl, h₁.trans h₂.symm, ?_⟩)
  cases p with
  | dot j =>
    obtain ⟨R', rfl⟩ := hs
    obtain rfl : R' = R := by simpa using hR
    by_contra hj
    refine hne ?_
    have hj' : number R' j ≠ 1 := fun e => hj (Fin.ext e)
    simp [pieceOp, dotValue, hj']
  | exchange a c =>
    intro e
    obtain ⟨p, q, R', hq, hp', rfl⟩ := isChain_pair_iff.1 hs
    exact hne (by rw [pieceOp, if_pos e])
  | _ => trivial

/-- On paths a placed elementary foam acts as its operator. -/
theorem pathOp_foamCell {lo hi : List (Rung m)} (p : Piece m lo hi) {s : List (Colouring m)}
    (hs : IsPath fits rungMove b (u ++ p.dom ++ v) s) :
    pathOp ℤ (genOp x) (foamCell b u p v) (Finsupp.single s 1) =
      labelOp (pieceOp x) u.length v.length p (Finsupp.single s 1) := by
  obtain ⟨pre, t, post, rfl, hpre, hpost, ⟨ht, R, hR, hok⟩, -⟩ := hs.exists_context fits_step
  rw [labelOp_single_context (pieceOp x) p hpre hpost]
  unfold foamCell
  rw [hok]
  dsimp only
  split_ifs with hp
  · rw [pathOp_ι]
    exact labelOp_single_context (genOp x) _ hpre hpost
  · rw [pieceOp_eq_zero p hp ht hR rfl, map_zero, map_zero, LinearMap.zero_apply]

variable (x) in
/-- The combination of foams `ρ` from `u` to `v` over `b` acts on paths as the operator `f`. -/
def ActsAs (b : Option (Labels m)) (u v : List (Rung m)) (ρ : Cell m)
    (f : Module.End K (List (Colouring m) →₀ K)) : Prop :=
  ρ ∈ foamCells b u v ∧
    ∀ c ∈ Finsupp.supported K K {s | IsPath fits rungMove b u s}, pathOp ℤ (genOp x) ρ c = f c

variable {ρ σ : Cell m} {f g : Module.End K (List (Colouring m) →₀ K)}

/-- A placed elementary foam acts as its operator. -/
theorem ActsAs.foamCell (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi)
    (v : List (Rung m)) :
    ActsAs x b (u ++ p.dom ++ v) (u ++ p.cod ++ v) (Sl2.foamCell b u p v)
      (labelOp (pieceOp x) u.length v.length p) := by
  refine ⟨foamCell_mem_cells u p v, fun c hc => sub_eq_zero.1 ?_⟩
  rw [← LinearMap.sub_apply]
  refine map_eq_zero_of_forall_single _ (fun s hs => ?_) hc
  rw [LinearMap.sub_apply, pathOp_foamCell p hs, sub_self]

/-- A placed elementary foam acts as its operator between the two words it joins. -/
theorem ActsAs.foamCell' (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi)
    (v : List (Rung m))
    {w₁ w₂ : List (Rung m)} (h₁ : u ++ p.dom ++ v = w₁) (h₂ : u ++ p.cod ++ v = w₂) :
    ActsAs x b w₁ w₂ (Sl2.foamCell b u p v) (labelOp (pieceOp x) u.length v.length p) :=
  h₁ ▸ h₂ ▸ ActsAs.foamCell u p v

/-- The empty diagram acts as the identity. -/
theorem ActsAs.one : ActsAs x b u u 1 LinearMap.id :=
  ⟨one_mem_cells b u, fun c _ => by rw [pathOp_one]⟩

/-- Composites act as composites. -/
theorem ActsAs.mul (h : ActsAs x b u v ρ f) (h' : ActsAs x b v w σ g) :
    ActsAs x b u w (ρ * σ) (g ∘ₗ f) := by
  refine ⟨mul_mem_cells h.1 h'.1, fun c hc => ?_⟩
  have hm := pathOp_mem_paths fits_step (genOp_mem (x := x)) h.1 hc
  rw [pathOp_mul, LinearMap.comp_apply, LinearMap.comp_apply, h'.2 _ hm, h.2 c hc]

/-- Sums act as sums. -/
theorem ActsAs.add (h : ActsAs x b u v ρ f) (h' : ActsAs x b u v σ g) :
    ActsAs x b u v (ρ + σ) (f + g) :=
  ⟨add_mem h.1 h'.1, fun c hc => by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h.2 c hc, h'.2 c hc]⟩

/-- Differences act as differences. -/
theorem ActsAs.sub (h : ActsAs x b u v ρ f) (h' : ActsAs x b u v σ g) :
    ActsAs x b u v (ρ - σ) (f - g) :=
  ⟨sub_mem h.1 h'.1, fun c hc => by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h.2 c hc, h'.2 c hc]⟩

/-- Multiples of the empty diagram act as scalars. -/
theorem ActsAs.smul_one (n : ℤ) :
    ActsAs x b u u (n • 1 : Cell m) ((n : K) • LinearMap.id) :=
  ⟨Submodule.smul_mem _ n (one_mem_cells b u), fun c _ => by
    rw [map_zsmul, pathOp_one, LinearMap.smul_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]⟩

/-- A combination that acts as an operator killing every path is killed on every path. -/
theorem ActsAs.eq_zero (h : ActsAs x b u v ρ f) {s : List (Colouring m)}
    (hs : IsPath fits rungMove b u s) (hf : f (Finsupp.single s 1) = 0) :
    pathOp ℤ (genOp x) ρ (Finsupp.single s 1) = 0 := by
  rw [h.2 _ (Finsupp.single_mem_supported K 1 hs), hf]

end FoamCat.Sl2.Colouring
