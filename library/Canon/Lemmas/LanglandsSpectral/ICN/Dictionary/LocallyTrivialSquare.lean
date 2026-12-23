import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorSquare

/-!
# Locally trivial torsors along a fibre product of algebras

Maps of locally trivial torsors into one over a fibre product of algebras are the compatible pairs
of maps into its restrictions, and along a thickening with a sectioned second factor locally
trivial torsors over the factors glue.

## Main results

* `LanglandsSpectral.LocallyTrivialTorsor.existsUnique_hom_of_square`
* `LanglandsSpectral.LocallyTrivialTorsor.exists_hom_of_square`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra DerivedGeometry DerivedGeometry.LocallyTrivialTorsor

namespace LanglandsSpectral.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **Maps into a torsor over a fibre product** are the compatible pairs of maps. -/
theorem existsUnique_hom_of_square {a b b₁ b₂ b₀ : LocallyTrivialTorsor k H} (r₁ : b ⟶ b₁)
    (r₂ : b ⟶ b₂) (q₁ : b₁ ⟶ b₀) (q₂ : b₂ ⟶ b₀) (hq : r₁ ≫ q₁ = r₂ ≫ q₂)
    (hinj : ∀ x y, r₁.base.hom x = r₁.base.hom y → r₂.base.hom x = r₂.base.hom y → x = y)
    (hglue : ∀ x₁ x₂, q₁.base.hom x₁ = q₂.base.hom x₂ →
      ∃ x, r₁.base.hom x = x₁ ∧ r₂.base.hom x = x₂)
    (χ : a.base ⟶ b.base) (a₁ : a ⟶ b₁) (a₂ : a ⟶ b₂) (h₁ : χ ≫ r₁.base = a₁.base)
    (h₂ : χ ≫ r₂.base = a₂.base) (ha : a₁ ≫ q₁ = a₂ ≫ q₂) :
    ∃! g : a ⟶ b, g.base = χ ∧ g ≫ r₁ = a₁ ∧ g ≫ r₂ = a₂ := by
  let a' := pushObj a χ
  obtain ⟨e₁, he₁, he₁'⟩ := exists_hom_comp_eq (pushHom a χ) a₁ r₁.base h₁
  obtain ⟨e₂, he₂, he₂'⟩ := exists_hom_comp_eq (pushHom a χ) a₂ r₂.base h₂
  let m₁ : AffineTorsor.Hom r₁.base.hom a'.torsor b₁.torsor :=
    ⟨e₁.map.toAlgHom, e₁.map.isEquivariant, fun x => (e₁.map.map_algebraMap x).trans
      (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he₁) x))⟩
  let m₂ : AffineTorsor.Hom r₂.base.hom a'.torsor b₂.torsor :=
    ⟨e₂.map.toAlgHom, e₂.map.isEquivariant, fun x => (e₂.map.map_algebraMap x).trans
      (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he₂) x))⟩
  have hm : q₁.map.toAlgHom.comp m₁.toAlgHom = q₂.map.toAlgHom.comp m₂.toAlgHom :=
    congrArg (fun f : a' ⟶ b₀ => f.map.toAlgHom) (show e₁ ≫ q₁ = e₂ ≫ q₂ from
      hom_ext_of_comp (pushHom a χ) (by
        change e₁.base ≫ q₁.base = e₂.base ≫ q₂.base
        rw [he₁, he₂]
        exact congrArg (fun f : b ⟶ b₀ => f.base) hq)
          (by rw [reassoc_of% he₁', reassoc_of% he₂', ha]))
  obtain ⟨g, ⟨hg₁, hg₂⟩, hu⟩ := AffineTorsor.Hom.existsUnique_of_square (T := b.torsor)
    (U := a'.torsor) hinj hglue r₁.map r₂.map q₁.map q₂.map
    (congrArg (fun f : b ⟶ b₀ => f.map.toAlgHom) hq) m₁ m₂ hm
  let g' : a' ⟶ b := ⟨𝟙 _, g⟩
  refine ⟨pushHom a χ ≫ g', ⟨Category.comp_id χ, ?_, ?_⟩, fun f hf => ?_⟩
  · rw [Category.assoc, show g' ≫ r₁ = e₁ from Hom.ext ((Category.id_comp _).trans he₁.symm) hg₁,
      he₁']
  · rw [Category.assoc, show g' ≫ r₂ = e₂ from Hom.ext ((Category.id_comp _).trans he₂.symm) hg₂,
      he₂']
  · obtain ⟨e, he, he'⟩ := exists_hom_comp_eq (pushHom a χ) f (𝟙 b.base)
      ((Category.comp_id χ).trans hf.1.symm)
    have hj : ∀ {c : LocallyTrivialTorsor k H} (r : b ⟶ c) (e₀ : a' ⟶ c) (a₀ : a ⟶ c),
        e₀.base = r.base → pushHom a χ ≫ e₀ = a₀ → f ≫ r = a₀ → e ≫ r = e₀ := fun r e₀ a₀ hb h h' =>
      hom_ext_of_comp (pushHom a χ)
        ((congrArg (· ≫ r.base) he).trans ((Category.id_comp _).trans hb.symm))
        (by rw [reassoc_of% he', h', h])
    let em : AffineTorsor.Hom (AlgHom.id k b.base) a'.torsor b.torsor :=
      ⟨e.map.toAlgHom, e.map.isEquivariant, fun x => (e.map.map_algebraMap x).trans
        (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x))⟩
    have hem : em = g := hu em
      ⟨congrArg (fun m : a' ⟶ b₁ => m.map.toAlgHom) (hj r₁ e₁ a₁ he₁ he₁' hf.2.1),
        congrArg (fun m : a' ⟶ b₂ => m.map.toAlgHom) (hj r₂ e₂ a₂ he₂ he₂' hf.2.2)⟩
    have eg : e = g' := Hom.ext he
      (congrArg (fun m : AffineTorsor.Hom (AlgHom.id k b.base) a'.torsor b.torsor =>
        m.toAlgHom) hem)
    rw [← he', eg]

/-- **Torsors over two algebras glue over their fibre product** when the second projection has a
section and the first algebra thickens the common quotient. -/
theorem exists_hom_of_square [Algebra.Smooth k H] {b₁ b₂ b₀ : LocallyTrivialTorsor k H}
    (q₁ : b₁ ⟶ b₀) (q₂ : b₂ ⟶ b₀) {B : CommAlgCat.{u} k} (f₁ : B ⟶ b₁.base) (f₂ : B ⟶ b₂.base)
    (hcomm : f₁ ≫ q₁.base = f₂ ≫ q₂.base) (s : b₂.base ⟶ B) (hs : s ≫ f₂ = 𝟙 _)
    (hg : Function.Surjective q₁.base.hom)
    (hker : IsNilpotent (RingHom.ker q₁.base.hom.toRingHom)) :
    ∃ (r₁ : pushObj b₂ s ⟶ b₁) (r₂ : pushObj b₂ s ⟶ b₂),
      r₁.base = f₁ ∧ r₂.base = f₂ ∧ r₁ ≫ q₁ = r₂ ≫ q₂ := by
  obtain ⟨r₁, r₂, h⟩ := AffineTorsor.exists_torsor_of_square (f₁ := f₁.hom) (f₂ := f₂.hom) s.hom
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hs)) hg hker
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hcomm)) q₁.map q₂.map
  exact ⟨⟨f₁, r₁⟩, ⟨f₂, r₂⟩, rfl, rfl, Hom.ext hcomm h⟩

end LanglandsSpectral.LocallyTrivialTorsor

end
