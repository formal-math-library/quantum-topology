import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.MonomialFrame
import Canon.Published3.Combinatorics.MongeArray

/-!
# The strict Monge inequality on the first rows and columns

The degeneration of frames uses the strict Monge inequality for the first `m` rows and `n` columns
of an infinite array.  This is the strict Monge property of the array of these rows and columns.
-/

namespace Published3.Links.MongeArray

open GarsideBaxter.DonaldsonThomas

/-- **The strict Monge inequality** for the first rows and columns of an array is the strict Monge
property of their array. -/
theorem isMonge_iff (m n : ℕ) (φ : ℕ → ℕ → ℤ) :
    IsMonge m n φ ↔ IsStrictMonge fun (r : Fin m) (l : Fin n) => φ r l :=
  ⟨fun h r r' hr l l' hl => h r r' l l' hr r'.2 hl l'.2, fun h r r' l l' hr hr' hl hl' =>
    @h ⟨r, hr.trans hr'⟩ ⟨r', hr'⟩ hr ⟨l, hl.trans hl'⟩ ⟨l', hl'⟩ hl⟩

end Published3.Links.MongeArray
