/-
Necks whose first map to the circle is a power of the second one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Cross
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Fourfold
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Germ
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RelabelledCover
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Number

/-!
# Straight necks

If the first map of a neck to the circle is a power of the second one, then it may be replaced by
the constant `1`: the covering stays, and the group acts through an automorphism.  So it is enough
to count solutions for such necks.

## Main definitions

* `FurtherProofs.PropertyP.shearSigns m`: the automorphism.
* `FurtherProofs.PropertyP.SurfaceNeck.straight K`: the neck with the constant `1`.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_straight`: the covering of the new neck.
* `FurtherProofs.PropertyP.hasFourfold_number_of_left_eq_one`: the reduction.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The first sign is multiplied by the power `m` of the second one. -/
def shearSigns (m : ℕ) : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ) where
  toFun g := ![g 0 * g 1 ^ m, g 1]
  invFun g := ![g 0 * g 1 ^ m, g 1]
  left_inv g := by
    ext i : 1
    fin_cases i <;> simp [mul_assoc, ← mul_pow]
  right_inv g := by
    ext i : 1
    fin_cases i <;> simp [mul_assoc, ← mul_pow]
  map_mul' g h := by
    ext i : 1
    fin_cases i <;> simp [mul_pow, mul_mul_mul_comm]

namespace SurfaceNeck

variable (K : SurfaceNeck)

/-- The neck with the constant `1` as its first map to the circle. -/
def straight : SurfaceNeck :=
  { K with
    left := fun _ => 1
    contMDiff_left := contMDiff_const
    norm_left := fun _ => norm_one }

/-- **The coverings of the two necks** are the same up to the labels. -/
theorem exists_straight {m : ℕ} (h : ∀ s, K.left s = K.right s ^ m) :
    ∃ f : K.straight.piece → K.piece.relabel (shearSigns m), Piece.IsEmbedding f ∧ Surjective f ∧
      ∀ x, K.base (f x) = K.straight.base x := by
  let a := K.straight.isLabelling.rootData
  let b := K.isLabelling.rootData
  have h0 : ∀ {u v z r l : ℂ}, u ^ 2 = 1 * z → v ^ 2 = r → l = r ^ m →
      (u * v ^ m) ^ 2 = l * z := fun {u v z r l} h0 h1 h2 => by
    rw [h2, ← h1, mul_pow, h0]
    ring
  let s (p : a.Cover) : b.Cover := ⟨(p.1.1, ![p.1.2 0 * p.1.2 1 ^ m, p.1.2 1]),
    Fin.forall_fin_two.2 ⟨h0 (p.2 0) (p.2 1) (h _), p.2 1⟩⟩
  have hs : Continuous s := by
    have h0 : Continuous (a.root 0) := RootData.continuous_root 0
    have h1 : Continuous (a.root 1) := RootData.continuous_root 1
    exact RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
      (RootData.continuous_proj.prodMk (continuous_pi (Fin.forall_fin_two.2
        ⟨h0.mul (h1.pow m), h1⟩)))
  refine IsLabelling.exists_relabel K.straight.isLabelling K.isLabelling finrank_neck
    K.isLocalFrameOn (shearSigns m) hs (fun _ => rfl) fun g p => RootData.Cover.ext rfl ?_
  refine Fin.forall_fin_two.2 ⟨?_, rfl⟩
  have h1 : ∀ {c d : ℤˣ} {u v : ℂ}, ((c : ℤ) * u) * ((d : ℤ) * v) ^ m =
      ((c * d ^ m : ℤˣ) : ℤ) * (u * v ^ m) := fun {c d u v} => by
    push_cast
    ring
  exact h1

variable {K} {X : TwistedSpace} {k : K.piece → X.toPiece} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)}

/-- The copies of the surface in the two necks. -/
theorem places_straight (hk : Piece.IsPart k) {f : K.straight.piece → K.piece}
    (hf : Surjective f) (hfb : ∀ x, K.base (f x) = K.straight.base x)
    (h : Piece.IsPart (Y := (X.relabel σ).toPiece) (k ∘ f)) (m : ℕ) :
    K.straight.places h m = (K.places hk m).map (Place.relabel σ) := by
  have h1 : ∀ {p p' : Place (X.relabel σ).toPiece}, p.region = p'.region → p.toFun = p'.toFun →
      p = p' := fun {p p'} h h' => by
    cases p
    cases p'
    simp only at h h'
    subst h h'
    rfl
  have h2 : ∀ {α : Type} [Zero α] {u : K.straight.piece → α} {u' : K.piece → α},
      (∀ x, u' (f x) = u x) → extend (k ∘ f) u 0 = extend k u' 0 := fun hu =>
    extend_comp_of_surjective hk.injective h.injective hf hu
  have h3 : extend (k ∘ f) K.straight.slab.time 0 = extend k K.slab.time 0 := h2 fun x => by
    show (Real.log ‖(K.base (f x)).1‖ + 1) / 2 = _
    rw [hfb]
    rfl
  have h4 : extend (k ∘ f) (fun x => K.straight.plane x / ‖K.straight.plane x‖) 0 =
      extend k (fun x => K.plane x / ‖K.plane x‖) 0 := h2 fun x => by
    rw [plane, hfb]
    rfl
  have h5 : ∀ i : ℕ, (K.straight.slab.map h).places i
      (List.replicate m ⟨_, K.straight.isAngle_slab.map h⟩) =
        ((K.slab.map hk).places i (List.replicate m ⟨_, K.isAngle_slab.map hk⟩)).map
          (Place.relabel σ) := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      refine fun i => congrArg₂ List.cons (h1 ?_ ?_) (ih _)
      · show (k ∘ f) '' univ = k '' univ
        rw [image_comp, image_univ, hf.range_eq]
      · exact congrArg₂ (fun (t : X → ℝ) (E : X → ℂ) x =>
          (stepBetween (slotTime (4 * i)) (slotTime (4 * i + 1)) (t x) : ℂ) +
            (1 - stepBetween (slotTime (4 * i)) (slotTime (4 * i + 1)) (t x)) * E x) h3 h4
  exact h5 0

/-- **Four insertions in a neck** may be counted in the straight neck. -/
theorem isFourfold_of_straight (hk : Piece.IsPart k) (hX : X.IsConnected)
    {f : K.straight.piece → K.piece} (hf : Surjective f)
    (hfb : ∀ x, K.base (f x) = K.straight.base x)
    (h : Piece.IsPart (Y := (X.relabel σ).toPiece) (k ∘ f))
    (h' : K.straight.IsFourfold number h) : K.IsFourfold number hk := by
  obtain ⟨V, W, hVW, hG, hd, hc, h1⟩ := h'
  have hr : range (k ∘ f) = range k := hf.range_comp k
  have hσ : ∀ {V : Set X}, (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, σ g • x ∈ V) →
      ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun hV g x hx => by
    have h2 := hV (σ.symm g) x hx
    rwa [σ.apply_symm_apply] at h2
  refine ⟨V, W, hVW, ⟨hσ hG.1, hσ hG.2⟩, hd, hr ▸ hc, fun l hl hlk hlV hn => ?_⟩
  have h2 : (K.places hk 4 ++ l).map (Place.relabel σ) =
      List.append (K.straight.places h 4) (l.map (Place.relabel σ)) :=
    List.map_append.trans (congrArg (List.append · (l.map (Place.relabel σ)))
      (places_straight hk hf hfb h 4).symm)
  exact fun h0 => h1 (hl.relabel σ) (List.forall_mem_map.2 fun p hp => hr ▸ hlk p hp)
    (List.forall_mem_map.2 hlV) (fun h0 => hn ((number_relabel σ hX hl).symm.trans h0))
    ((congrArg (number (X.relabel σ)) h2).symm.trans
      ((number_relabel σ hX (isSeparated_append hk hl hlk 4)).trans h0))

/-- The straight neck separates the space, too. -/
theorem IsSeparating.straight (hs : K.IsSeparating k) {f : K.straight.piece → K.piece}
    (hf : Surjective f) (hfb : ∀ x, K.base (f x) = K.straight.base x) :
    K.straight.IsSeparating (X := X.relabel σ) (k ∘ f) := by
  obtain ⟨U, hU, hUG, hc, hk1, hk2⟩ := hs
  have h2 (P : ℂ → Prop) : k ∘ f '' {x | P (K.straight.plane x)} = k '' {x | P (K.plane x)} := by
    have h3 : {x | P (K.straight.plane x)} = f ⁻¹' {x | P (K.plane x)} := by
      ext x
      exact iff_of_eq (congrArg P (congrArg Prod.fst (hfb x)).symm)
    rw [h3, image_comp, image_preimage_eq _ hf]
  exact ⟨U, hU, fun g => hUG (σ g),
    (congrArg (fun s => IsClosed (U ∪ s)) (h2 fun z => ‖z‖ = 1)).mpr hc,
    (h2 fun z => ‖z‖ < 1).trans_subset hk1,
    (congrArg (Disjoint U) (h2 fun z => 1 < ‖z‖)).mpr hk2⟩

end SurfaceNeck

/-- **The effect of four insertions**: it is enough to count for necks whose first map to the circle
is constant. -/
theorem hasFourfold_number_of_left_eq_one (h : ∀ ⦃K : SurfaceNeck⦄ ⦃X : TwistedSpace⦄
    ⦃k : K.piece → X.toPiece⦄ (hk : Piece.IsPart k), K.complexity = 2 → (∀ s, K.left s = 1) →
      Piece.CarriesField k (fun _ => unitI) X.complexField → K.IsSeparating k → X.IsConnected →
        K.IsFourfold number hk) : HasFourfold number := by
  rintro K X k hk hK ⟨m, hm⟩ hkv hs hX
  obtain ⟨f, hf, hfs, hfb⟩ := K.exists_straight hm
  have h1 := (hk.relabel (shearSigns m)).comp hf.isPart
  exact SurfaceNeck.isFourfold_of_straight hk hX hfs hfb h1 (h h1 hK (fun _ => rfl)
    ((hkv.relabel (shearSigns m)).comp (hf.carriesField fun _ => rfl)
      (hk.relabel (shearSigns m)) hf.isPart) (hs.straight hfs hfb) (hX.relabel _))

end FurtherProofs.PropertyP
