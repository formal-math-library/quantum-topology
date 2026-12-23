import Canon.Lemmas.Topology.TetrahedralGluing.Surgery
import Canon.Published2.GluingIso
import Canon.Published2.GluingIso.Relabel

/-!
# Relabelled gluings

The proofs carry a gluing `K` of tetrahedra along a bijection `e` of the tetrahedra and along
relabellings `π` of their vertices, to the gluing `K.relabel e π`.  This is the official
relabelling, and the only gluing to which `e` and `π` give an isomorphism from `K` in the official
sense.

## Main results

* `Published2.Links.TetrahedralGluing.relabel_eq`
* `Published2.Links.TetrahedralGluing.exists_iso_iff_eq_relabel`
-/

namespace Published2.Links.TetrahedralGluing

variable {σ σ' : Type} {K : TetrahedralGluing σ} (e : σ ≃ σ') (π : σ → Equiv.Perm (Fin 4))

/-- **Relabelled gluings.**  For all gluings, all bijections of the tetrahedra and all relabellings
of their vertices, the gluing of the proofs is the official relabelling. -/
theorem relabel_eq : K.relabel e π = GluingIso.relabel K e π := rfl

/-- A bijection `e` of the tetrahedra and relabellings `π` of their vertices are those of an
isomorphism from `K` to `L` in the official sense if and only if `L` is the gluing to which the
proofs carry `K` along `e` and `π`. -/
theorem exists_iso_iff_eq_relabel {L : TetrahedralGluing σ'} :
    (∃ φ : GluingIso.Iso K L, φ.tetrahedron = e ∧ φ.relabel = π) ↔ L = K.relabel e π := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    have h (f : σ' × Fin 4) : f = (φ.tetrahedron (φ.tetrahedron.symm f.1),
        φ.relabel (φ.tetrahedron.symm f.1) ((φ.relabel (φ.tetrahedron.symm f.1))⁻¹ f.2)) := by simp
    exact TetrahedralGluing.Patch.gluing_ext
      (fun f => congr(L.partner $(h f)).trans (φ.partner_eq (_, _)))
      fun f => congr(L.vertexMap $(h f)).trans (φ.vertexMap_eq (_, _))
  · rintro rfl
    exact ⟨⟨e, π, fun f => by simp [TetrahedralGluing.relabel],
      fun f => by simp [TetrahedralGluing.relabel]⟩, rfl, rfl⟩

end Published2.Links.TetrahedralGluing
