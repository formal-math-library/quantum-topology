/-
The closing map of a link picture in plat position is the closing map of the plat.
-/
import Canon.Lemmas.Kontsevich.Link.Kappa
import Canon.Lemmas.Kontsevich.Plat.DatumOrder
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.PlatClosure

/-!
# The closing map of a picture in plat position

The closing map `Kontsevich.LinkInvariance.kappa` of a link picture is defined on the chord
diagrams on the edges of the picture, the closing map `StrandChord.Plat.kappa` of a plat on the
chord diagrams on its `2 * n` strands, labelled by their top places.  When the edges of a link
picture are the strands of a plat, an element on the strands, carried to the edges, has the same
image under both closing maps.

* `Kontsevich.LinkInvariance.kappa_pull_eq_plat_kappa`: the closing map of a link picture whose
  edges correspond to the strands of a plat, with the directions, components and cyclic orders
  of the plat.
* `Kontsevich.Plat.Datum.kappa_picture_pull`: the closing map of the picture of a plat datum,
  whose edges are named by the bottom places of the strands.
-/

open ChordDiagram StrandChord

namespace Kontsevich

namespace LinkInvariance

variable {n k : ℕ} (R : Type*) [CommRing R]

/-- **The closing map of a picture in plat position.**  Let the edges of a link picture `M`
correspond, by `θ`, to the strands of a plat labelled by their top places, so that an edge is
ascending exactly when its strand is, the component of an edge is the closed curve of its
strand, and the component number `i` runs through the edges in the order in which the closed
curve number `i` of the plat runs through its strands.  Then the closing map of `M`, at an
element on the strands carried to the edges, is the closing map of the plat. -/
theorem kappa_pull_eq_plat_kappa (M : LinkPicture k) (θ : Fin M.c ≃ Fin (2 * n))
    {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n} (hf : StrandChord.Plat.IsBase τ f)
    (hup : ∀ e, M.up e = StrandChord.Plat.isUp (θ e)) (hcomp : ∀ e, M.comp e = hf.comp (θ e))
    (horder : ∀ i, (M.order i).map θ = StrandChord.Plat.order τ f i)
    (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R M (ChordAlgebra.pull R (fun e => some (θ e)) X) = StrandChord.Plat.kappa R τ f X := by
  have hpf : ∀ (e : Fin M.c) (a : Fin (2 * n)),
      (fun e => some (θ e)) e = some a ↔ θ.symm a = e := fun e a => by
    simp only [Option.some.injEq]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
      fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hp0 : Function.Injective (fun e : Fin M.c => (e, 0)) := fun a b h => (Prod.mk.inj h).1
  have hr : (fun a => M.up (θ.symm a)) = StrandChord.Plat.isUp :=
    funext fun a => by rw [hup, Equiv.apply_symm_apply]
  have hidx : ∀ (l : List (Fin M.c)) (e : Fin M.c), (l.map θ).idxOf (θ e) = l.idxOf e := by
    intro l e
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.map_cons]
      by_cases h : y = e
      · rw [h, List.idxOf_cons_self, List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ fun h' => h (θ.injective h'), List.idxOf_cons_ne _ h, ih]
  have ho' : ∀ e, e ∈ M.order (M.comp e) := fun e => by
    have h : θ e ∈ StrandChord.Plat.order τ f (hf.comp (θ e)) := (hf.mem_order_iff _ _).mpr rfl
    rw [← horder, ← hcomp, List.mem_map] at h
    obtain ⟨x, hx, hxe⟩ := h
    rwa [θ.injective hxe] at hx
  rw [StrandChord.Plat.kappa_of_isBase R hf]
  unfold kappa
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ChordAlgebra.glue_pull_of_injective (R := R) hpf hp0 M.up X, hr]
  congr 1
  refine ChordAlgebra.closures_glue R (fun a => (hf.mem_order_iff a _).mpr rfl) ho'
    (p := fun a => (θ.symm a, 0)) (fun a b h => θ.symm.injective (Prod.mk.inj h).1)
    StrandChord.Plat.isUp
    (fun a => by rw [hcomp, Equiv.apply_symm_apply]) ?_ X
  intro a b _ hlt
  rw [← horder] at hlt
  have ha := hidx (M.order (hf.comp a)) (θ.symm a)
  have hb := hidx (M.order (hf.comp a)) (θ.symm b)
  rw [Equiv.apply_symm_apply] at ha hb
  exact Or.inl (by rw [← ha, ← hb]; exact hlt)

end LinkInvariance

namespace Plat

variable {n k : ℕ} (R : Type*) [CommRing R]

/-- **The closing map of the picture of a plat datum.**  The edges of the picture of a plat
datum are named by the bottom places of the strands, the strands of the plat by their top
places.  When the permutation of the datum keeps the parity of the places, an element on the
strands, carried to the edges by the permutation, has the same image under the closing map of
the picture as under the closing map of the plat. -/
theorem Datum.kappa_picture_pull (D : Datum n)
    (hτ : ∀ a, ((D.τ a : Fin (2 * n)) : ℕ) % 2 = (a : ℕ) % 2) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D.τ f g) (X : ChordAlgebra R (Fin (2 * n))) :
    LinkInvariance.kappa R (D.picture f g) (ChordAlgebra.pull R (fun e => some (D.τ e)) X) =
      StrandChord.Plat.kappa R D.τ f X := by
  refine LinkInvariance.kappa_pull_eq_plat_kappa R (D.picture f g) D.τ
    (hf.strandChord hτ) (fun e => ?_) (fun e => ?_) (fun i => rfl) X
  · exact (StrandChord.Plat.isUp_apply hτ e).symm
  · exact (hf.apply_slot hτ e).trans ((hf.strandChord hτ).comp_apply e).symm

end Plat

end Kontsevich
