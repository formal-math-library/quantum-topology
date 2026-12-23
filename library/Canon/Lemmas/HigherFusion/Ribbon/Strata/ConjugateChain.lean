import Canon.Lemmas.HigherFusion.Ribbon.Strata.Conjugate

/-!
# Conjugation of isomorphisms of bundles over the simplex

A chain of isomorphisms of bundles over the simplex goes over to conjugates of the bundles.

## Main definitions

* `HigherFusion.Region.BundleChain.conj`: the conjugate chain.
-/

open Set

noncomputable section

namespace HigherFusion.Region.BundleChain

open ParameterSpace (cube)

variable {P : ParameterSpace} {q n : ℕ} (c : BundleChain P q n)
  (κ : ∀ a, (c.bundle a).Conjugation)

/-- The isomorphisms of the conjugates. -/
def conjIso (a b : Fin (q + 1)) (j : Fin (n + 1)) : (P.prod (cube j)).Space → Fin 3 → ℝ :=
  ((κ a).U j).indicator fun x => (κ b).map j (c.iso a b j ((κ a).inv j x, x.2), x.2)

/-- Their homotopies of frames. -/
def conjIsoFrame (a b : Fin (q + 1)) (j : Fin (n + 1)) :
    (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  ((κ a).U j).indicator fun x t => (κ b).mapFrame j (c.iso a b j ((κ a).inv j x, x.2), x.2) t *
    (c.isoFrame a b j ((κ a).inv j x, x.2) t * (κ a).invFrame j x t)

variable {κ}

/-- The isomorphisms of the conjugates on the resolutions. -/
theorem conjIso_of_mem {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ (κ a).U j) :
    c.conjIso κ a b j x = (κ b).map j (c.iso a b j ((κ a).inv j x, x.2), x.2) ∧
      ∀ t, c.conjIsoFrame κ a b j x t =
        (κ b).mapFrame j (c.iso a b j ((κ a).inv j x, x.2), x.2) t *
          (c.isoFrame a b j ((κ a).inv j x, x.2) t * (κ a).invFrame j x t) :=
  ⟨indicator_of_mem hx fun x => (κ b).map j (c.iso a b j ((κ a).inv j x, x.2), x.2),
    congrFun (indicator_of_mem hx fun x t =>
      (κ b).mapFrame j (c.iso a b j ((κ a).inv j x, x.2), x.2) t *
        (c.isoFrame a b j ((κ a).inv j x, x.2) t * (κ a).invFrame j x t))⟩

/-- The isomorphisms of the conjugates are framed maps. -/
theorem isFramedMap_conjIso (a b : Fin (q + 1)) (j : Fin (n + 1)) :
    IsFramedMap (resolved ((κ a).fibre j) ((κ a).U j)) (resolved ((κ b).fibre j) ((κ b).U j))
      ((κ a).U j) (c.conjIso κ a b j) (c.conjIsoFrame κ a b j) := by
  have h₁ := ((κ a).isFramedMap_inv j).comp (c.isFramedMap a b j) fun _ => (κ a).inv_mem
  have h₂ := h₁.comp ((κ b).isFramedMap_map j) fun x hx => (h₁.mapsTo x hx).2
  have e : ∀ x ∈ (κ a).U j, ((κ a).U j).indicator (fun x => c.iso a b j ((κ a).inv j x, x.2)) x =
    c.iso a b j ((κ a).inv j x, x.2) := fun x hx => indicator_of_mem hx _
  refine (congrArg₂ (IsFramedMap _ _ _) ?_ ?_).mp h₂
  · exact indicator_congr fun x hx => congrArg (fun y => (κ b).map j (y, x.2)) (e x hx)
  · exact indicator_congr fun x hx => funext fun t =>
      congrArg₂ (fun y F => (κ b).mapFrame j (y, x.2) t * F) (e x hx)
        (congrFun (indicator_of_mem hx _) t)

/-- The isomorphisms of the conjugates lead to their resolutions. -/
theorem conjIso_mem {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ (κ a).U j) :
    (c.conjIso κ a b j x, x.2) ∈ (κ b).U j :=
  ((c.isFramedMap_conjIso a b j).mapsTo x hx).2

/-- The isomorphisms of the conjugates, seen in the bundles. -/
theorem inv_conjIso {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ (κ a).U j) :
    (κ b).inv j (c.conjIso κ a b j x, x.2) = c.iso a b j ((κ a).inv j x, x.2) ∧
      ∀ t, (κ b).invFrame j (c.conjIso κ a b j x, x.2) t * c.conjIsoFrame κ a b j x t =
        c.isoFrame a b j ((κ a).inv j x, x.2) t * (κ a).invFrame j x t := by
  have h := c.conjIso_of_mem b hx
  have h' := (κ b).inv_map j _ (c.iso_mem a b ((κ a).inv_mem hx))
  rw [h.1]
  exact ⟨h'.1, fun t => by rw [h.2, ← mul_assoc, h'.2, one_mul]⟩

/-- **The conjugate chain.** -/
def conj (κ : ∀ a, (c.bundle a).Conjugation) : BundleChain P q n where
  bundle a := (κ a).bundle
  iso := c.conjIso κ
  isoFrame := c.conjIsoFrame κ
  isFramedMap := c.isFramedMap_conjIso
  refl a j x hx := by
    have h := c.conjIso_of_mem a hx
    have h' := c.refl a j _ ((κ a).inv_mem hx)
    have h'' := (κ a).map_inv j x hx
    rw [h'.1] at h
    refine ⟨h.1.trans h''.1, fun t => (h.2 t).trans ?_⟩
    rw [h'.2, one_mul, h''.2]
  trans a b d j x hx := by
    have h := c.conjIso_of_mem d (c.conjIso_mem b hx)
    have h' := c.inv_conjIso b hx
    have h'' := c.trans a b d j _ ((κ a).inv_mem hx)
    have h₃ := c.conjIso_of_mem d hx
    rw [h'.1, h''.1] at h
    refine ⟨h.1.trans h₃.1.symm, fun t => ?_⟩
    rw [h.2, h₃.2, ← h''.2, mul_assoc, mul_assoc, h'.2, mul_assoc]
  link a b i j h x hx hi := by
    have hx' := (κ a).inv_mem hx
    let w := toLower h x ((c.bundle a).link i j h ((κ a).inv j x, x.2))
    have hw : w ∈ (c.bundle a).U i := (c.bundle a).toLower_mem h hx' hi
    have e := c.inv_conjIso b hx
    obtain ⟨l, l'⟩ : (c.bundle b).link i j h (c.iso a b j ((κ a).inv j x, x.2), x.2) =
        c.iso a b i w ∧ ∀ t, (c.bundle b).frame i j h (c.iso a b j ((κ a).inv j x, x.2), x.2) t *
          c.isoFrame a b j ((κ a).inv j x, x.2) t = c.isoFrame a b i w t *
            (c.bundle a).frame i j h ((κ a).inv j x, x.2) t := c.link a b i j h _ hx' hi
    have hb := (κ b).link_eq h (c.conjIso_mem b hx) hi
    have hb' := (κ b).frame_eq h (c.conjIso_mem b hx) hi
    have ha := (κ a).link_eq h hx hi
    have ha' := (κ a).frame_eq h hx hi
    have hz := c.conjIso_of_mem b ((κ a).map_mem hw)
    have hz' := (κ a).inv_map i w hw
    dsimp only at hb hb'
    rw [e.1, l] at hb
    rw [e.1, l] at hb'
    rw [hz'.1] at hz
    refine ⟨hb.trans (hz.1.symm.trans (congrArg (fun y => c.conjIso κ a b i (toLower h x y))
      ha.symm)), fun t => ?_⟩
    refine (congrArg (· * _) (hb' t)).trans (Eq.trans ?_ (congrArg₂ (· * ·)
      ((congrArg (fun y => c.conjIsoFrame κ a b i (toLower h x y) t) ha).trans (hz.2 t))
        (ha' t)).symm)
    rw [mul_assoc, mul_assoc, e.2, ← mul_assoc ((c.bundle b).frame i j h _ t), l']
    have key (A B C D E F : Matrix (Fin 3) (Fin 3) ℝ) (h : E * F = 1) :
        A * (B * C * D) = A * (B * E) * (F * (C * D)) := by
      rw [mul_assoc A, mul_assoc B E, ← mul_assoc E F, h, one_mul, mul_assoc B]
    exact key _ _ _ _ _ _ (hz'.2 t)

end HigherFusion.Region.BundleChain

end
