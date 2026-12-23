/-
Classes of configurations are classes of string links; straight insertion and the factorisation.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Lemmas.LinkHomotopy.Insertion.Section

/-!
# Classes of configurations and of string links

Every configuration over points of the open disc is link-homotopic to the configuration of a
string link, so the two groups of classes agree.  In this language a configuration with a vertical
`i`-th strand whose other strands avoid the wall over an escape arc is the straight insertion of
the class of the others, and every class factors uniquely as an element of the kernel of deleting
the `i`-th string times such an insertion.

## Main definitions and results

* `LinkHomotopy.classEquiv`: the isomorphism of the two groups.
* `LinkHomotopy.classEquiv_insertion`: straight insertion for configurations.
* `LinkHomotopy.existsUnique_factor`: the factorisation.
-/

open Set Function
open scoped unitInterval ContDiff
open DiscStringLink (openDisc centres HomotopyClass IsEscapeArc)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ}

/-- Every configuration over points of the open disc is link-homotopic to a string link. -/
theorem exists_discStringLink_homotopic {p : Fin n ↪ openDisc} (c : Config (centres p)) :
    ∃ γ : DiscStringLink p, c.Homotopic (Config.ofDisc γ) := by
  obtain ⟨x, h0, h1, hm, hne, hx, hhom⟩ := Config.exists_ofPlanar_mem Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected subset_rfl (centres_mem_ball p) (centres_injective p) c
  obtain ⟨g, hg, hgr, hgW, hgne, hgd⟩ :=
    Config.exists_smooth_planar Metric.isOpen_ball subset_rfl x h0 h1 hm hne hx
  refine ⟨DiscStringLink.ofHorizontal p (fun j t => ⟨g j t, hgW j t⟩) hg
    (fun j t ht => Subtype.ext (hgr j t ht))
    fun j k t e => by_contra fun h => hgne j k h t (congrArg Subtype.val e), ?_⟩
  exact hhom.trans (hgd _ fun j t => rfl)

/-- The classes of string links are the classes of configurations. -/
theorem configClassHom_bijective (p : Fin n ↪ openDisc) : Bijective (configClassHom p) := by
  refine ⟨configClassHom_injective p, fun a => ?_⟩
  obtain ⟨c, rfl⟩ := a.exists_mk_eq
  obtain ⟨γ, hγ⟩ := exists_discStringLink_homotopic c
  exact ⟨HomotopyClass.mk γ, (configClassHom_mk γ).trans (ConfigClass.mk_eq_mk_iff.2 hγ.symm)⟩

/-- The isomorphism of the classes of string links with those of configurations. -/
def classEquiv (p : Fin n ↪ openDisc) : HomotopyClass p ≃* ConfigClass p :=
  MulEquiv.ofBijective (configClassHom p) (configClassHom_bijective p)

/-- The value on the class of a string link. -/
theorem classEquiv_mk {p : Fin n ↪ openDisc} (γ : DiscStringLink p) :
    classEquiv p (HomotopyClass.mk γ) = ConfigClass.mk (Config.ofDisc γ) :=
  rfl

variable {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- A configuration with a vertical `i`-th strand whose other strands avoid the wall over an
escape arc is the straight insertion of the class of its other strands. -/
theorem classEquiv_insertion (hα : IsEscapeArc p i α) {c : Config (centres p)}
    (hci : ∀ t, (c.path i t).1 = centres p i)
    (hcK : ∀ j, j ≠ i → ∀ t, ‖(c.path j t).1‖ < 1 ∧ (c.path j t).1 ∉ range α)
    {τ : HomotopyClass (i.succAboveEmb.trans p)} {u : HomotopyClass p}
    (hu : HomotopyClass.IsStraightInsertion i α τ u)
    (hτ : classEquiv _ τ = ConfigClass.mk (p := i.succAboveEmb.trans p)
      (c.restrict i.succAbove Fin.succAbove_right_injective)) :
    classEquiv p u = ConfigClass.mk c := by
  obtain ⟨-, γ, hγ, hγK, rfl, rfl⟩ := hu
  rw [classEquiv_mk] at hτ ⊢
  replace hτ := ConfigClass.mk_eq_mk_iff.1 hτ
  rw [ConfigClass.mk_eq_mk_iff]
  exact Config.homotopic_of_insertion α hα.1 hα.2.1 (norm_le_one_of_isEscapeArc hα)
    hα.2.2.2.2 (fun t => hγ t) hci
    (fun j hj t => ⟨mem_ball_zero_iff.1 (γ.strand j t).2, fun ⟨s, hs⟩ => hγK j hj t s hs.symm⟩)
    hcK hτ

/-- **Unique factorisation.**  Every class is, uniquely, an element of the kernel of deleting the
`i`-th string times the straight insertion of its image. -/
theorem existsUnique_factor (hα : IsEscapeArc p i α) (x : HomotopyClass p) :
    ∃! k : HomotopyClass p, HomotopyClass.sublinkHom i.succAboveEmb k = 1 ∧
      ∃ u, x = k * u ∧ HomotopyClass.IsStraightInsertion i α
        (HomotopyClass.sublinkHom i.succAboveEmb x) u := by
  obtain ⟨s, hs, hsec⟩ := exists_insertionHom hα
  set δ := HomotopyClass.sublinkHom (p := p) i.succAboveEmb
  obtain ⟨v, hv⟩ := isUnit_homotopyClass (s (δ x))
  refine ⟨x * ↑v⁻¹, ⟨?_, s (δ x), by rw [← hv, Units.inv_mul_cancel_right], (hs _ _).2 rfl⟩, ?_⟩
  · obtain ⟨w, hw⟩ := isUnit_homotopyClass (δ x)
    have h : δ ↑v⁻¹ * δ x = 1 := by
      conv_lhs => rw [← hsec (δ x), ← map_mul, ← hv, Units.inv_mul, map_one]
    rw [map_mul, left_inv_eq_right_inv h (show δ x * ↑w⁻¹ = 1 by rw [← hw, Units.mul_inv]),
      ← hw, Units.mul_inv]
  · rintro k ⟨-, u, rfl, hu⟩
    rw [← hv.trans ((hs _ _).1 hu), Units.mul_inv_cancel_right]

end LinkHomotopy

end
